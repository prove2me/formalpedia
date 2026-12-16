-- Prove2me | solution 1 for Chemotaxis.Paper1.wholeLineSlab_le_chiPosEquilibriumDescent_of_positive_resolver_pde
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:32:56.536504+00:00
-- url     : https://prove2.me/submissions/06b0b8d3-e0b1-43a3-9711-94d5636f635e

import Definitions.hex_5c.hex_11.Def_Chemotaxis_Paper1_WholeLineCauchyChiPosLongTimeBound
import Definitions.hex_9a.hex_6a.Def_Chemotaxis_Paper1_WholeLineChiPosEquilibriumDescent
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology Function MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
theorem effectiveReactionLip_nonneg {p : CMParams} {A : ℝ} (hA : 0 ≤ A) :
    0 ≤ effectiveReactionLip p A := by
  unfold effectiveReactionLip
  have : 0 ≤ (p.α + 1) * A ^ p.α :=
    mul_nonneg (by linarith [p.hα]) (Real.rpow_nonneg hA _)
  linarith
/-- The effective reaction difference bound for the w < 0 case:
  f(u) - f(B) ≤ effectiveReactionLip * (B - u) for u ≤ B ∈ [0, A]. -/
theorem effectiveReaction_sub_le
    {p : CMParams} (hχ_nonneg : 0 ≤ p.χ) (hχ_lt : p.χ < 1)
    {u B A : ℝ} (hu : 0 ≤ u) (huB : u ≤ B) (hBA : B ≤ A) (hA : 0 ≤ A) :
    u * (1 - (1 - p.χ) * u ^ p.α) - B * (1 - (1 - p.χ) * B ^ p.α) ≤
      effectiveReactionLip p A * (B - u) := by
  have hone_chi : 0 ≤ 1 - p.χ := by linarith
  have hchi_le : 1 - p.χ ≤ 1 := by linarith
  have hα1 : 1 ≤ p.α + 1 := by linarith [p.hα]
  have huA : u ≤ A := huB.trans hBA
  have humα : u * u ^ p.α = u ^ (p.α + 1) := by
    by_cases hu0 : u = 0
    · subst hu0; simp [Real.zero_rpow (by linarith [p.hα] : p.α + 1 ≠ 0)]
    · have := Real.rpow_add (lt_of_le_of_ne hu (Ne.symm hu0)) p.α 1
      rw [Real.rpow_one] at this; linarith
  have hBmα : B * B ^ p.α = B ^ (p.α + 1) := by
    by_cases hB0 : B = 0
    · subst hB0; simp [Real.zero_rpow (by linarith [p.hα] : p.α + 1 ≠ 0)]
    · have := Real.rpow_add (lt_of_le_of_ne (hu.trans huB) (Ne.symm hB0)) p.α 1
      rw [Real.rpow_one] at this; linarith
  have hLip := (rpow_m_lipschitz_on_Icc hα1 hA).dist_le_mul
    u ⟨hu, huA⟩ B ⟨hu.trans huB, hBA⟩
  rw [Real.coe_toNNReal _ (rpowLip_nonneg hα1 hA)] at hLip
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr
    (Real.rpow_le_rpow hu huB (by linarith [p.hα]))),
    Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr huB)] at hLip
  simp only [neg_sub] at hLip
  -- hLip : B^{α+1} - u^{α+1} ≤ rpowLip(α+1, A) * (B - u)
  have hBu : 0 ≤ B - u := sub_nonneg.mpr huB
  have hLipBu : 0 ≤ rpowLip (p.α + 1) A * (B - u) :=
    mul_nonneg (rpowLip_nonneg hα1 hA) hBu
  calc u * (1 - (1 - p.χ) * u ^ p.α) - B * (1 - (1 - p.χ) * B ^ p.α)
      = (u - B) + (1 - p.χ) * (B ^ (p.α + 1) - u ^ (p.α + 1)) := by
        rw [← humα, ← hBmα]; ring
    _ ≤ 0 + rpowLip (p.α + 1) A * (B - u) := by
        have h1 : u - B ≤ 0 := sub_nonpos.mpr huB
        have h2 : (1 - p.χ) * (B ^ (p.α + 1) - u ^ (p.α + 1)) ≤
            (1 - p.χ) * (rpowLip (p.α + 1) A * (B - u)) :=
          mul_le_mul_of_nonneg_left hLip hone_chi
        have h3 : (1 - p.χ) * (rpowLip (p.α + 1) A * (B - u)) ≤
            1 * (rpowLip (p.α + 1) A * (B - u)) :=
          mul_le_mul_of_nonneg_right hchi_le hLipBu
        linarith
    _ = rpowLip (p.α + 1) A * (B - u) := by ring
    _ ≤ effectiveReactionLip p A * (B - u) := by
        have hRpowLipLe : rpowLip (p.α + 1) A ≤ effectiveReactionLip p A := by
          unfold effectiveReactionLip rpowLip
          have : (p.α + 1) - 1 = p.α := by ring
          rw [this]; linarith
        exact mul_le_mul_of_nonneg_right hRpowLipLe hBu
end Chemotaxis.Paper1
end
end

section
open Real
noncomputable section
namespace Chemotaxis.Paper1
/-- Tangent-line inequality for real powers at `1`, valid for every exponent
`1 ≤ n`.  Sharpening of `rpow_bernoulli`, whose `2 ≤ n` hypothesis is not
needed by its own proof. -/
theorem rpow_tangent_at_one_of_one_le {r n : ℝ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    n * r - (n - 1) ≤ r ^ n := by
  by_cases hrr : r = 1
  · subst hrr; simp [Real.one_rpow]
  have hr1 : 1 < r := lt_of_le_of_ne hr (Ne.symm hrr)
  have hconv := convexOn_rpow hn
  have h1mem : (1 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr zero_le_one
  have hrmem : r ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (zero_le_one.trans hr)
  have hderiv : HasDerivAt (fun x : ℝ => x ^ n) (n * 1 ^ (n - 1)) 1 :=
    hasDerivAt_rpow_const (Or.inl one_ne_zero)
  rw [Real.one_rpow, mul_one] at hderiv
  have hslope := hconv.le_slope_of_hasDerivAt h1mem hrmem hr1 hderiv
  simp only [Real.one_rpow, slope_def_field] at hslope
  have hr_pos : 0 < r - 1 := sub_pos.mpr hr1
  rw [le_div_iff₀ hr_pos] at hslope
  linarith
/-- Scaled supercritical gap, the form consumed by the ceiling supersolution:
for `0 < M ≤ B`, the `d`-power gap weighted by `B ^ (q+1)` dominates the linear
increment scaled by `d * M ^ (q+d)`. -/
theorem rpow_supercritical_scaled_gap {M B q d : ℝ}
    (hM : 0 < M) (hMB : M ≤ B) (hq : 0 ≤ q) (hd : 0 < d) :
    d * M ^ (q + d) * (B - M) ≤ B ^ (q + 1) * (B ^ d - M ^ d) := by
  have hB : 0 < B := hM.trans_le hMB
  have hMd : (0 : ℝ) < M ^ d := Real.rpow_pos_of_pos hM d
  have hMd1 : (0 : ℝ) < M ^ (d + 1) := Real.rpow_pos_of_pos hM (d + 1)
  -- (A) homogeneous tangent inequality at the base point `M`
  have htan : (d + 1) * (B / M) - d ≤ (B / M) ^ (d + 1) := by
    have h0 := rpow_tangent_at_one_of_one_le (r := B / M) (n := d + 1)
      ((one_le_div hM).mpr hMB) (by linarith)
    have hsub : d + 1 - 1 = d := by ring
    rwa [hsub] at h0
  rw [Real.div_rpow hB.le hM.le] at htan
  have hsplitM : M ^ (d + 1) = M ^ d * M := by
    rw [Real.rpow_add hM, Real.rpow_one]
  have hA : (d + 1) * B * M ^ d - d * M ^ (d + 1) ≤ B ^ (d + 1) := by
    have hmul := mul_le_mul_of_nonneg_right htan hMd1.le
    rw [div_mul_cancel₀ _ hMd1.ne'] at hmul
    calc
      (d + 1) * B * M ^ d - d * M ^ (d + 1)
          = ((d + 1) * (B / M) - d) * M ^ (d + 1) := by
            rw [hsplitM]; field_simp
      _ ≤ B ^ (d + 1) := hmul
  -- (B) one-step gap at exponent `d`
  have hsplitB : B ^ (d + 1) = B ^ d * B := by
    rw [Real.rpow_add hB, Real.rpow_one]
  have hBd : d * M ^ d * (B - M) ≤ B * (B ^ d - M ^ d) := by
    rw [hsplitB] at hA
    rw [hsplitM] at hA
    nlinarith [hA]
  -- weight by `B ^ q ≥ M ^ q` and reassemble
  have hMq : (0 : ℝ) < M ^ q := Real.rpow_pos_of_pos hM q
  have hBq : M ^ q ≤ B ^ q := Real.rpow_le_rpow hM.le hMB hq
  have hnonneg : 0 ≤ d * M ^ d * (B - M) :=
    mul_nonneg (mul_nonneg hd.le hMd.le) (by linarith)
  have hsplitBq : B ^ (q + 1) = B ^ q * B := by
    rw [Real.rpow_add hB, Real.rpow_one]
  have hsplitMq : M ^ (q + d) = M ^ q * M ^ d := by
    rw [← Real.rpow_add hM]
  calc
    d * M ^ (q + d) * (B - M)
        = M ^ q * (d * M ^ d * (B - M)) := by rw [hsplitMq]; ring
    _ ≤ B ^ q * (d * M ^ d * (B - M)) := by
          exact mul_le_mul_of_nonneg_right hBq hnonneg
    _ ≤ B ^ q * (B * (B ^ d - M ^ d)) := by
          exact mul_le_mul_of_nonneg_left hBd
            (Real.rpow_nonneg hB.le q)
    _ = B ^ (q + 1) * (B ^ d - M ^ d) := by rw [hsplitBq]; ring
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Real
noncomputable section
namespace Chemotaxis.Paper1
theorem wholeLineCauchyChiPosSupercriticalRate_pos
    {p : CMParams} (hsuper : p.m + p.γ - 1 < p.α) :
    0 < wholeLineCauchyChiPosSupercriticalRate p := by
  unfold wholeLineCauchyChiPosSupercriticalRate
  linarith
/-- One-sided Lipschitz estimate for the supercritical field: the same
constant `effectiveReactionLip` as the critical branch suffices, because for
`χ ≥ 0` the chemotactic power difference is favorable at a lower contact. -/
theorem supercriticalEffectiveReaction_sub_le
    {p : CMParams} (hχ : 0 ≤ p.χ)
    {u B A : ℝ} (hu : 0 ≤ u) (huB : u ≤ B) (hBA : B ≤ A) (hA : 0 ≤ A) :
    supercriticalEffectiveReaction p u - supercriticalEffectiveReaction p B ≤
      effectiveReactionLip p A * (B - u) := by
  -- the χ-free specialization of the committed critical estimate
  let p0 : CMParams := ⟨p.m, p.α, p.γ, 0, p.hm, p.hα, p.hγ⟩
  have hbase := effectiveReaction_sub_le (p := p0)
    (le_refl (0 : ℝ)) (by norm_num) hu huB hBA hA
  have hlip : effectiveReactionLip p0 A = effectiveReactionLip p A := rfl
  rw [hlip] at hbase
  have hbase' : reactionFun p.α u - reactionFun p.α B ≤
      effectiveReactionLip p A * (B - u) := by
    have hrw : ∀ s : ℝ,
        s * (1 - (1 - (p0.χ : ℝ)) * s ^ p0.α) = reactionFun p.α s := by
      intro s
      change s * (1 - (1 - (0 : ℝ)) * s ^ p.α) = reactionFun p.α s
      unfold reactionFun
      ring
    rw [hrw u, hrw B] at hbase
    exact hbase
  -- the chemotactic power difference is favorable at a lower contact
  have hmono : u ^ (p.m + p.γ) ≤ B ^ (p.m + p.γ) :=
    Real.rpow_le_rpow hu huB (by linarith [p.hm, p.hγ])
  have hchem : p.χ * u ^ (p.m + p.γ) - p.χ * B ^ (p.m + p.γ) ≤ 0 := by
    nlinarith
  unfold supercriticalEffectiveReaction
  linarith
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Real Set
noncomputable section
namespace Chemotaxis.Paper1
theorem chiPosEquilibriumCeiling_one_le
    (p : CMParams) (hχ : 0 ≤ p.χ)
    (hsuper : p.m + p.γ - 1 < p.α) :
    1 ≤ chiPosEquilibriumCeiling p := by
  rw [chiPosEquilibriumCeiling, dif_pos ⟨hχ, hsuper⟩]
  exact (Classical.choose_spec
    (exists_chiPosEquilibriumRoot p hχ hsuper)).1
theorem chiPosEquilibriumCeiling_eq_zero
    (p : CMParams) (hχ : 0 ≤ p.χ)
    (hsuper : p.m + p.γ - 1 < p.α) :
    chiPosEquilibriumEq p (chiPosEquilibriumCeiling p) = 0 := by
  rw [chiPosEquilibriumCeiling, dif_pos ⟨hχ, hsuper⟩]
  exact (Classical.choose_spec
    (exists_chiPosEquilibriumRoot p hχ hsuper)).2.2
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Function MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
theorem wholeLineCauchyChiPosEquilibriumDescent_zero
    (p : CMParams) (C : ℝ) :
    wholeLineCauchyChiPosEquilibriumDescent p C 0 = C := by
  simp [wholeLineCauchyChiPosEquilibriumDescent]
theorem wholeLineCauchyChiPosEquilibriumDescent_hasDerivAt
    (p : CMParams) (C t : ℝ) :
    HasDerivAt (wholeLineCauchyChiPosEquilibriumDescent p C)
      (-wholeLineCauchyChiPosSupercriticalRate p *
        ((C - chiPosEquilibriumCeiling p) *
          Real.exp (-wholeLineCauchyChiPosSupercriticalRate p * t))) t := by
  have hlin : HasDerivAt
      (fun s : ℝ => -wholeLineCauchyChiPosSupercriticalRate p * s)
      (-wholeLineCauchyChiPosSupercriticalRate p) t := by
    simpa using (hasDerivAt_id t).const_mul
      (-wholeLineCauchyChiPosSupercriticalRate p)
  have hexp := hlin.exp
  have hderiv :=
    (hexp.const_mul (C - chiPosEquilibriumCeiling p)).const_add
      (chiPosEquilibriumCeiling p)
  convert hderiv using 1 <;> (try rfl)
  ring
theorem wholeLineCauchyChiPosEquilibriumDescent_base_le
    {p : CMParams} {C : ℝ}
    (hC : chiPosEquilibriumCeiling p ≤ C) (t : ℝ) :
    chiPosEquilibriumCeiling p ≤
      wholeLineCauchyChiPosEquilibriumDescent p C t := by
  unfold wholeLineCauchyChiPosEquilibriumDescent
  have hexp : 0 < Real.exp
      (-wholeLineCauchyChiPosSupercriticalRate p * t) := Real.exp_pos _
  nlinarith [sub_nonneg.mpr hC, hexp.le]
theorem wholeLineCauchyChiPosEquilibriumDescent_le
    {p : CMParams} {C t : ℝ}
    (hC : chiPosEquilibriumCeiling p ≤ C)
    (hsuper : p.m + p.γ - 1 < p.α) (ht : 0 ≤ t) :
    wholeLineCauchyChiPosEquilibriumDescent p C t ≤ C := by
  unfold wholeLineCauchyChiPosEquilibriumDescent
  have hrate := wholeLineCauchyChiPosSupercriticalRate_pos hsuper
  have hexp_le : Real.exp
      (-wholeLineCauchyChiPosSupercriticalRate p * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  nlinarith [sub_nonneg.mpr hC]
/-- The exact equilibrium supports the positive rate `α - (m + γ - 1)` for
every ceiling height above it. -/
theorem chiPosEquilibriumDescent_supersolution
    {p : CMParams} (hχ : 0 ≤ p.χ)
    (hsuper : p.m + p.γ - 1 < p.α)
    {B : ℝ} (hB : chiPosEquilibriumCeiling p ≤ B) :
    p.χ * B ^ (p.m + p.γ) + reactionFun p.α B +
        wholeLineCauchyChiPosSupercriticalRate p *
          (B - chiPosEquilibriumCeiling p) ≤ 0 := by
  let q : ℝ := p.m + p.γ - 1
  let d : ℝ := p.α - q
  let M : ℝ := chiPosEquilibriumCeiling p
  have hq0 : (0 : ℝ) ≤ q := by
    dsimp [q]
    linarith [p.hm, p.hγ]
  have hd : 0 < d := by
    dsimp [d, q]
    linarith
  have hM1 : (1 : ℝ) ≤ M := by
    dsimp [M]
    exact chiPosEquilibriumCeiling_one_le p hχ hsuper
  have hM0 : (0 : ℝ) < M := zero_lt_one.trans_le hM1
  have hB0 : (0 : ℝ) < B := hM0.trans_le hB
  have hBM : 0 ≤ B - M := sub_nonneg.mpr hB
  have heq : chiPosEquilibriumEq p M = 0 := by
    dsimp [M]
    exact chiPosEquilibriumCeiling_eq_zero p hχ hsuper
  have hgap := rpow_supercritical_scaled_gap hM0 hB hq0 hd
  have hMpow1 : (1 : ℝ) ≤ M ^ (q + d) :=
    Real.one_le_rpow hM1 (add_nonneg hq0 hd.le)
  have hrateGap :
      d * (B - M) ≤ B ^ (q + 1) * (B ^ d - M ^ d) := by
    calc
      d * (B - M) ≤ d * M ^ (q + d) * (B - M) := by
        nlinarith [mul_nonneg hd.le hBM]
      _ ≤ B ^ (q + 1) * (B ^ d - M ^ d) := hgap
  have hMsplit : M ^ p.α = M ^ q * M ^ d := by
    rw [← Real.rpow_add hM0]
    congr 1
    dsimp [d, q]
    ring
  have hrootProduct : M ^ q * (M ^ d - p.χ) = 1 := by
    unfold chiPosEquilibriumEq at heq
    rw [hMsplit] at heq
    nlinarith
  have hrootGapPos : 0 < M ^ d - p.χ := by
    have hMqPos : 0 < M ^ q := Real.rpow_pos_of_pos hM0 q
    nlinarith
  have hBq : M ^ q ≤ B ^ q :=
    Real.rpow_le_rpow hM0.le hB hq0
  have hBqOne : B ^ (q + 1) = B ^ q * B := by
    rw [Real.rpow_add hB0, Real.rpow_one]
  have hpay : B ≤ B ^ (q + 1) * (M ^ d - p.χ) := by
    rw [hBqOne]
    calc
      B = (M ^ q * (M ^ d - p.χ)) * B := by rw [hrootProduct]; ring
      _ ≤ (B ^ q * (M ^ d - p.χ)) * B := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hBq hrootGapPos.le) hB0.le
      _ = B ^ q * B * (M ^ d - p.χ) := by ring
  have hbudget :
      B ^ (q + 1) * (B ^ d - M ^ d) ≤
        B ^ (q + 1) * (B ^ d - p.χ) - B := by
    nlinarith [hpay]
  have hchemExp : q + 1 = p.m + p.γ := by
    dsimp [q]
    ring
  have htotalExp : q + 1 + d = p.α + 1 := by
    dsimp [d, q]
    ring
  have htotalPow : B ^ (q + 1) * B ^ d = B ^ (p.α + 1) := by
    rw [← Real.rpow_add hB0, htotalExp]
  have hreactionPow : B * B ^ p.α = B ^ (p.α + 1) := by
    calc
      B * B ^ p.α = B ^ (1 : ℝ) * B ^ p.α := by rw [Real.rpow_one]
      _ = B ^ ((1 : ℝ) + p.α) := by rw [← Real.rpow_add hB0]
      _ = B ^ (p.α + 1) := by ring_nf
  have hreaction : reactionFun p.α B = B - B ^ (p.α + 1) := by
    unfold reactionFun
    rw [mul_sub, mul_one, hreactionPow]
  have hfield :
      B ^ (q + 1) * (B ^ d - p.χ) - B =
        -(p.χ * B ^ (p.m + p.γ) + reactionFun p.α B) := by
    rw [mul_sub, htotalPow, hchemExp, hreaction]
    ring
  have hrateDef : wholeLineCauchyChiPosSupercriticalRate p = d := by
    rfl
  rw [hrateDef]
  linarith [hrateGap, hbudget, hfield]
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter Topology Function MeasureTheory Real Set
open Chemotaxis

theorem solution
    (p : CMParams) (hχ_pos : 0 < p.χ)
    (hsuper : p.m + p.γ - 1 < p.α)
    {T C A : ℝ} {u : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hC : chiPosEquilibriumCeiling p ≤ C)
    (hcont : Continuous (fun q : ℝ × ℝ => u q.1 q.2))
    (hnonneg : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, 0 ≤ u t x)
    (hupper : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, u t x ≤ A)
    (hinit : ∀ x, u 0 x ≤ C)
    (htime : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun s : ℝ => u s x)
        (deriv (fun s : ℝ => u s x) t) t)
    (hspace1 : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => u t y)
        (deriv (fun y : ℝ => u t y) x) x)
    (hspace2 : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => deriv (fun z : ℝ => u t z) y)
        (deriv (fun y : ℝ => deriv (fun z : ℝ => u t z) y) x) x)
    (hpde : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      deriv (fun s : ℝ => u s x) t =
        deriv (fun y : ℝ => deriv (fun z : ℝ => u t z) y) x -
          p.χ *
            (p.m * (u t x) ^ (p.m - 1) *
                deriv (fun y : ℝ => u t y) x *
                deriv (frozenElliptic p (u t)) x +
              (u t x) ^ p.m *
                (frozenElliptic p (u t) x - (u t x) ^ p.γ)) +
          reactionFun p.α (u t x)) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x,
      u t x ≤ wholeLineCauchyChiPosEquilibriumDescent p C t := by
  let B : ℝ → ℝ := wholeLineCauchyChiPosEquilibriumDescent p C
  let w : ℝ → ℝ → ℝ := fun t x => u t x - B t
  have hA0 : 0 ≤ A := by
    linarith [hnonneg 0 ⟨le_rfl, hT.le⟩ 0,
      hupper 0 ⟨le_rfl, hT.le⟩ 0]
  have hrate_pos : 0 < wholeLineCauchyChiPosSupercriticalRate p :=
    wholeLineCauchyChiPosSupercriticalRate_pos hsuper
  have hbase_one : 1 ≤ chiPosEquilibriumCeiling p :=
    chiPosEquilibriumCeiling_one_le p hχ_pos.le hsuper
  have hbase_pos : 0 < chiPosEquilibriumCeiling p :=
    zero_lt_one.trans_le hbase_one
  have hC0 : 0 ≤ C := hbase_pos.le.trans hC
  have hBbase : ∀ t, chiPosEquilibriumCeiling p ≤ B t := fun t =>
    wholeLineCauchyChiPosEquilibriumDescent_base_le hC t
  have hBC : ∀ t ∈ Set.Icc (0 : ℝ) T, B t ≤ C := by
    intro t ht
    exact wholeLineCauchyChiPosEquilibriumDescent_le hC hsuper ht.1
  have hcontw : Continuous (fun q : ℝ × ℝ => w q.1 q.2) := by
    have hBcont : Continuous B := by
      change Continuous fun t =>
        chiPosEquilibriumCeiling p +
          (C - chiPosEquilibriumCeiling p) *
            Real.exp (-wholeLineCauchyChiPosSupercriticalRate p * t)
      fun_prop
    exact hcont.sub (hBcont.comp continuous_fst)
  have hupperw : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, w t x ≤ A := by
    intro t ht x
    dsimp [w]
    linarith [hupper t ht x, hBbase t, hbase_pos]
  have hinitw : ∀ x, w 0 x ≤ 0 := by
    intro x
    simpa [w, B, wholeLineCauchyChiPosEquilibriumDescent_zero] using hinit x
  have hBderiv : ∀ t, HasDerivAt B
      (-wholeLineCauchyChiPosSupercriticalRate p *
        (B t - chiPosEquilibriumCeiling p)) t := by
    intro t
    have hderiv := wholeLineCauchyChiPosEquilibriumDescent_hasDerivAt p C t
    convert hderiv using 1
    simp [B, wholeLineCauchyChiPosEquilibriumDescent]
  have hdtw : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun s : ℝ => w s x)
        (deriv (fun s : ℝ => u s x) t +
          wholeLineCauchyChiPosSupercriticalRate p *
            (B t - chiPosEquilibriumCeiling p)) t := by
    intro t x ht
    dsimp [w]
    convert (htime ht).sub (hBderiv t) using 1 <;> (try rfl)
    ring
  have htimew : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun s : ℝ => w s x)
        (deriv (fun s : ℝ => w s x) t) t := by
    intro t x ht
    exact (hdtw ht).differentiableAt.hasDerivAt
  have hspace1w : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => w t y)
        (deriv (fun y : ℝ => w t y) x) x := by
    intro t x ht
    have hd := (hspace1 (t := t) (x := x) ht).sub_const (B t)
    simpa [w] using hd.differentiableAt.hasDerivAt
  have hderivw : ∀ t,
      (fun y : ℝ => deriv (fun z : ℝ => w t z) y) =
        fun y : ℝ => deriv (fun z : ℝ => u t z) y := by
    intro t
    funext y
    simp [w, deriv_sub_const]
  have hspace2w : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => deriv (fun z : ℝ => w t z) y)
        (deriv (fun y : ℝ => deriv (fun z : ℝ => w t z) y) x) x := by
    intro t x ht
    rw [hderivw]
    exact hspace2 ht
  let L : ℝ := wholeLineSlabSup T w
  let K : ℝ := p.χ * p.m * A ^ (p.m - 1) * A ^ p.γ
  let R : ℝ := max C A
  have hR0 : 0 ≤ R := le_max_of_le_left hC0
  let Kreact : ℝ := effectiveReactionLip p R
  let G : ℝ → ℝ := fun r =>
    Kreact * max (-r) 0 -
      wholeLineCauchyChiPosSupercriticalRate p * max r 0
  have hK : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg (mul_nonneg (mul_nonneg hχ_pos.le
      (zero_le_one.trans p.hm)) (Real.rpow_nonneg hA0 _))
      (Real.rpow_nonneg hA0 _)
  have hKreact : 0 ≤ Kreact := effectiveReactionLip_nonneg hR0
  have hGcont : Continuous G := by
    dsimp [G]
    fun_prop
  have hGstrict : 0 < wholeLineSlabSup T w →
      G (wholeLineSlabSup T w) < 0 := by
    intro hL
    have hL0 : 0 ≤ L := hL.le
    have hnegL : -L ≤ 0 := neg_nonpos.mpr hL0
    dsimp [G]
    rw [max_eq_right hnegL, max_eq_left hL0]
    simpa only [mul_zero, zero_sub, neg_lt_zero] using
      mul_pos hrate_pos hL
  have hpdew : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      deriv (fun s : ℝ => w s x) t ≤
        deriv (fun y : ℝ => deriv (fun z : ℝ => w t z) y) x +
          K * |deriv (fun y : ℝ => w t y) x| + G (w t x) := by
    intro t x ht
    have htIcc : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
    have hu0 : 0 ≤ u t x := hnonneg t htIcc x
    have huA : u t x ≤ A := hupper t htIcc x
    have hwL : w t x ≤ L := le_wholeLineSlabSup hT.le hupperw htIcc x
    have hsliceCont : Continuous (u t) :=
      hcont.comp (continuous_const.prodMk continuous_id)
    have hvxA : |deriv (frozenElliptic p (u t)) x| ≤ A ^ p.γ := by
      have hvA : frozenElliptic p (u t) x ≤ A ^ p.γ :=
        frozenElliptic_le_of_rpow_le p (Real.rpow_nonneg hA0 _) hsliceCont
          (hnonneg t htIcc) (fun y => Real.rpow_le_rpow (hnonneg t htIcc y)
            (hupper t htIcc y) (zero_le_one.trans p.hγ)) x
      exact (frozenElliptic_deriv_abs_le p
        ⟨hsliceCont, ⟨A, fun y => by
          rw [abs_of_nonneg (hnonneg t htIcc y)]
          exact hupper t htIcc y⟩⟩
        (hnonneg t htIcc) x).trans hvA
    have humA : (u t x) ^ (p.m - 1) ≤ A ^ (p.m - 1) :=
      Real.rpow_le_rpow hu0 huA (sub_nonneg.mpr p.hm)
    have hdrift :
        -(p.χ * (p.m * (u t x) ^ (p.m - 1) *
            deriv (fun y : ℝ => u t y) x *
            deriv (frozenElliptic p (u t)) x)) ≤
          K * |deriv (fun y : ℝ => u t y) x| := by
      calc
        -(p.χ * (p.m * (u t x) ^ (p.m - 1) *
              deriv (fun y : ℝ => u t y) x *
              deriv (frozenElliptic p (u t)) x))
            ≤ |p.χ * (p.m * (u t x) ^ (p.m - 1) *
              deriv (fun y : ℝ => u t y) x *
              deriv (frozenElliptic p (u t)) x)| :=
              (le_abs_self _).trans_eq (abs_neg _)
        _ = p.χ * p.m * (u t x) ^ (p.m - 1) *
              |deriv (fun y : ℝ => u t y) x| *
              |deriv (frozenElliptic p (u t)) x| := by
              rw [abs_mul, abs_mul, abs_mul, abs_mul,
                abs_of_pos hχ_pos,
                abs_of_nonneg (zero_le_one.trans p.hm),
                abs_of_nonneg (Real.rpow_nonneg hu0 _)]
              ring
        _ ≤ K * |deriv (fun y : ℝ => u t y) x| := by
              dsimp [K]
              have hux0 : 0 ≤ |deriv (fun y : ℝ => u t y) x| := abs_nonneg _
              have huv :
                  (u t x) ^ (p.m - 1) *
                      |deriv (frozenElliptic p (u t)) x| ≤
                    A ^ (p.m - 1) * A ^ p.γ :=
                mul_le_mul humA hvxA (abs_nonneg _)
                  (Real.rpow_nonneg hA0 _)
              have hcoef : 0 ≤ p.χ * p.m :=
                mul_nonneg hχ_pos.le (zero_le_one.trans p.hm)
              calc
                p.χ * p.m * (u t x) ^ (p.m - 1) *
                      |deriv (fun y : ℝ => u t y) x| *
                      |deriv (frozenElliptic p (u t)) x|
                    = (p.χ * p.m) *
                        |deriv (fun y : ℝ => u t y) x| *
                        ((u t x) ^ (p.m - 1) *
                          |deriv (frozenElliptic p (u t)) x|) := by ring
                _ ≤ (p.χ * p.m) *
                        |deriv (fun y : ℝ => u t y) x| *
                        (A ^ (p.m - 1) * A ^ p.γ) :=
                  mul_le_mul_of_nonneg_left huv (mul_nonneg hcoef hux0)
                _ = p.χ * p.m * A ^ (p.m - 1) * A ^ p.γ *
                      |deriv (fun y : ℝ => u t y) x| := by ring
    have hv_nonneg : 0 ≤ frozenElliptic p (u t) x :=
      frozenElliptic_nonneg p (hnonneg t htIcc) x
    have hchem_favorable :
        -(p.χ * ((u t x) ^ p.m *
            (frozenElliptic p (u t) x - (u t x) ^ p.γ))) ≤
          p.χ * (u t x) ^ p.m * (u t x) ^ p.γ := by
      have hum : 0 ≤ (u t x) ^ p.m := Real.rpow_nonneg hu0 _
      have hnonneg_term :
          0 ≤ p.χ * (u t x) ^ p.m * frozenElliptic p (u t) x :=
        mul_nonneg (mul_nonneg hχ_pos.le hum) hv_nonneg
      nlinarith
    have humγ :
        (u t x) ^ p.m * (u t x) ^ p.γ = (u t x) ^ (p.m + p.γ) := by
      by_cases hu00 : u t x = 0
      · simp only [hu00, Real.zero_rpow (by linarith [p.hm] : p.m ≠ 0),
          Real.zero_rpow (by linarith [p.hγ] : p.γ ≠ 0),
          Real.zero_rpow (by linarith [p.hm, p.hγ] : p.m + p.γ ≠ 0),
          zero_mul]
      · exact (Real.rpow_add
          (lt_of_le_of_ne hu0 (Ne.symm hu00)) p.m p.γ).symm
    have heff_react :
        p.χ * (u t x) ^ p.m * (u t x) ^ p.γ +
            reactionFun p.α (u t x) =
          supercriticalEffectiveReaction p (u t x) := by
      rw [mul_assoc, humγ]
      rfl
    have hreaction :
        supercriticalEffectiveReaction p (u t x) +
          wholeLineCauchyChiPosSupercriticalRate p *
            (B t - chiPosEquilibriumCeiling p) ≤ G (w t x) := by
      by_cases hw0 : 0 ≤ w t x
      · have huBase : chiPosEquilibriumCeiling p ≤ u t x := by
          dsimp [w] at hw0
          linarith [hBbase t]
        have hsuper_u :=
          chiPosEquilibriumDescent_supersolution hχ_pos.le hsuper huBase
        have hsuper_u' :
            supercriticalEffectiveReaction p (u t x) +
                wholeLineCauchyChiPosSupercriticalRate p *
                  (u t x - chiPosEquilibriumCeiling p) ≤ 0 := by
          simpa [supercriticalEffectiveReaction] using hsuper_u
        have hcalc :
            supercriticalEffectiveReaction p (u t x) +
                wholeLineCauchyChiPosSupercriticalRate p *
                  (B t - chiPosEquilibriumCeiling p) =
              (supercriticalEffectiveReaction p (u t x) +
                wholeLineCauchyChiPosSupercriticalRate p *
                  (u t x - chiPosEquilibriumCeiling p)) -
                wholeLineCauchyChiPosSupercriticalRate p *
                  (u t x - B t) := by ring
        dsimp [G]
        rw [max_eq_right (neg_nonpos.mpr hw0), max_eq_left hw0]
        dsimp [w] at hw0 ⊢
        linarith [hcalc]
      · have hwneg : w t x < 0 := lt_of_not_ge hw0
        have huB : u t x ≤ B t := by
          dsimp [w] at hwneg
          linarith
        have hBtR : B t ≤ R :=
          (hBC t htIcc).trans (le_max_left C A)
        have hsuper_B :=
          chiPosEquilibriumDescent_supersolution hχ_pos.le hsuper (hBbase t)
        have hsuper_B' :
            supercriticalEffectiveReaction p (B t) +
                wholeLineCauchyChiPosSupercriticalRate p *
                  (B t - chiPosEquilibriumCeiling p) ≤ 0 := by
          simpa [supercriticalEffectiveReaction] using hsuper_B
        have hLip := supercriticalEffectiveReaction_sub_le
          hχ_pos.le hu0 huB hBtR hR0
        dsimp [G]
        rw [max_eq_left (neg_nonneg.mpr hwneg.le),
          max_eq_right hwneg.le]
        dsimp [w] at hwneg ⊢
        linarith
    have hdt : deriv (fun s : ℝ => w s x) t =
        deriv (fun s : ℝ => u s x) t +
          wholeLineCauchyChiPosSupercriticalRate p *
            (B t - chiPosEquilibriumCeiling p) := (hdtw ht).deriv
    have hd1 : deriv (fun y : ℝ => w t y) x =
        deriv (fun y : ℝ => u t y) x := by
      simp [w, deriv_sub_const]
    have hd2 : deriv (fun y : ℝ => deriv (fun z : ℝ => w t z) y) x =
        deriv (fun y : ℝ => deriv (fun z : ℝ => u t z) y) x := by
      rw [hderivw]
    rw [hdt, hpde ht, hd1, hd2]
    dsimp [G] at hreaction ⊢
    have hkey :
        -(p.χ * (p.m * (u t x) ^ (p.m - 1) *
            deriv (fun y : ℝ => u t y) x *
            deriv (frozenElliptic p (u t)) x +
          (u t x) ^ p.m *
            (frozenElliptic p (u t) x - (u t x) ^ p.γ))) +
        reactionFun p.α (u t x) +
          wholeLineCauchyChiPosSupercriticalRate p *
            (B t - chiPosEquilibriumCeiling p) ≤
          K * |deriv (fun y : ℝ => u t y) x| + G (w t x) := by
      have hsplit :
          -(p.χ * (p.m * (u t x) ^ (p.m - 1) *
              deriv (fun y : ℝ => u t y) x *
              deriv (frozenElliptic p (u t)) x +
            (u t x) ^ p.m *
              (frozenElliptic p (u t) x - (u t x) ^ p.γ)))
          = -(p.χ * (p.m * (u t x) ^ (p.m - 1) *
              deriv (fun y : ℝ => u t y) x *
              deriv (frozenElliptic p (u t)) x)) +
            -(p.χ * ((u t x) ^ p.m *
              (frozenElliptic p (u t) x - (u t x) ^ p.γ))) := by ring
      rw [hsplit]
      have h1 := hdrift
      have h2 := hchem_favorable
      have h3 : p.χ * (u t x) ^ p.m * (u t x) ^ p.γ +
          reactionFun p.α (u t x) +
            wholeLineCauchyChiPosSupercriticalRate p *
              (B t - chiPosEquilibriumCeiling p) ≤
          G (w t x) := by
        rw [heff_react]
        exact hreaction
      linarith
    linarith
  have hwslab : wholeLineSlabSup T w ≤ 0 :=
    wholeLineSlabSup_le_of_scalar_pde hT hK hcontw hupperw hinitw
      hGcont hGstrict htimew hspace1w hspace2w hpdew
  intro t ht x
  have hwle : w t x ≤ wholeLineSlabSup T w :=
    le_wholeLineSlabSup hT.le hupperw ht x
  dsimp [w, B] at hwle ⊢
  linarith
