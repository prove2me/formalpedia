-- Prove2me | solution 1 for RideHailingAV.PureHV.assumption_2_positive_demand
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-16T11:40:50.73527+00:00
-- url     : https://prove2.me/submissions/ae25c4e3-c7cc-41c0-b03d-de21fb04a10f

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Order.MonotoneContinuity
import Definitions.hex_89.hex_e6.Def_RideHailingAV_PureHV_Market
import Definitions.hex_d1.hex_e2.Def_RideHailingAV_PureHV_IsLooseMarket

open RideHailingAV.PureHV
set_option autoImplicit false

private theorem supplyCore (M : Market) (ha : 0 < M.a) (ht2 : 0 < M.t2) :
    StrictMonoOn (minSupply M) (Set.Ici 0) ∧
      Set.BijOn (minSupply M) (Set.Ici 0) (Set.Ici 0) := by
  let r : ℝ → ℝ := fun s => M.a * s ^ (-M.r) + M.t2
  let costs : ℝ → Set ℝ := fun d => (fun s => s + d * r s) '' Set.Ioi 0
  have hrate (s : ℝ) (hs : 0 < s) : M.t2 ≤ r s :=
    le_add_of_nonneg_left (mul_nonneg ha.le (Real.rpow_nonneg hs.le _))
  have hne (d : ℝ) : (costs d).Nonempty := ⟨1 + d * r 1, 1, (show (0:ℝ) < 1 from zero_lt_one), rfl⟩
  have hlb (d : ℝ) (hd : 0 ≤ d) : ∀ z ∈ costs d, d * M.t2 ≤ z := by
    rintro _ ⟨s,hs,rfl⟩
    exact (mul_le_mul_of_nonneg_left (hrate s hs) hd).trans
      (le_add_of_nonneg_left (le_of_lt hs))
  have hmin (d s : ℝ) (hd : 0 ≤ d) (hs : 0 < s) :
      minSupply M d ≤ s + d * r s :=
    csInf_le (s := costs d) ⟨d * M.t2, hlb d hd⟩ ⟨s,hs,rfl⟩
  have hlo (d : ℝ) (hd : 0 ≤ d) : d * M.t2 ≤ minSupply M d :=
    le_csInf (hne d) (hlb d hd)
  have hmono : StrictMonoOn (minSupply M) (Set.Ici 0) := by
    intro x hx y _ hxy
    have hb : minSupply M x + (y-x) * M.t2 ≤ minSupply M y := by
      apply le_csInf (hne y)
      rintro _ ⟨s,hs,rfl⟩
      have hk := mul_le_mul_of_nonneg_left (hrate s hs) (sub_nonneg.mpr hxy.le)
      nlinarith only [hk, hmin x s hx hs]
    exact (lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hxy) ht2)).trans_le hb
  refine ⟨hmono, ?_, hmono.injOn, ?_⟩
  · intro x hx
    exact (mul_nonneg (show 0 ≤ x from hx) ht2.le).trans (hlo x hx)
  intro y hy
  change 0 ≤ y at hy
  let A : Set ℝ := {d | 0 ≤ d ∧ y ≤ minSupply M d}
  have hA : A.Nonempty := by
    have hd := div_nonneg hy ht2.le
    exact ⟨y / M.t2, hd, (div_mul_cancel₀ y ht2.ne').symm.le.trans (hlo _ hd)⟩
  let D := sInf A
  have hD : 0 ≤ D := le_csInf hA fun _ h => h.1
  have habove : y ≤ minSupply M D := by
    apply le_csInf (hne D)
    rintro _ ⟨s,hs,rfl⟩
    have hr := ht2.trans_le (hrate s hs)
    have hq : (y-s) / r s ≤ D := by
      apply le_csInf hA
      intro d hd
      apply (div_le_iff₀ hr).mpr
      have : y ≤ s + d * r s := hd.2.trans (hmin d s hd.1 hs)
      linarith
    linarith [(div_le_iff₀ hr).mp hq]
  refine ⟨D, hD, le_antisymm ?_ habove⟩
  by_contra! h
  have hpos : 0 < minSupply M D := hy.trans_lt h
  have hDpos : 0 < D := by
    by_contra! hzero
    have hz := hmin D (minSupply M D / 2) hD (half_pos hpos)
    have hD0 := le_antisymm hzero hD
    rw [hD0, zero_mul, add_zero] at hz
    rw [hD0] at hpos
    linarith
  let c := y / minSupply M D
  have hc : 0 ≤ c := div_nonneg hy hpos.le
  have hc1 : c < 1 := (div_lt_one hpos).mpr h
  have hsmall : c * D ∈ A := by
    refine ⟨mul_nonneg hc hD, le_csInf (hne (c * D)) ?_⟩
    rintro _ ⟨s,hs,rfl⟩
    calc
      y = c * minSupply M D := (div_mul_cancel₀ y hpos.ne').symm
      _ ≤ c * (s + D * r s) := mul_le_mul_of_nonneg_left (hmin D s hD hs) hc
      _ ≤ s + c * D * r s := by
        rw [mul_add, ← mul_assoc]
        exact add_le_add_left (mul_le_of_le_one_left (le_of_lt hs) hc1.le) _
  have hcontra : D ≤ c * D := csInf_le ⟨0, fun _ hd => hd.1⟩ hsmall
  exact (not_le_of_gt (mul_lt_of_lt_one_left hDpos hc1)) hcontra

private theorem gapContinuous (M : Market) (ha : 0 < M.a) (ht2 : 0 < M.t2)
    (m : ℝ) : ContinuousOn (fun d => revenue M m d - laborCost M d) (Set.Ici 0) := by
  have hs := supplyCore M ha ht2
  let e : Set.Ici (0:ℝ) ≃o Set.Ici (0:ℝ) :=
    { toEquiv := hs.2.equiv _
      map_rel_iff' := hs.1.le_iff_le (Subtype.property _) (Subtype.property _) }
  have hc : ContinuousOn (minSupply M) (Set.Ici 0) :=
    continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp e.continuous)
  unfold revenue invDemand laborCost wage
  exact ((continuousOn_id.mul (continuousOn_const.mul
    (continuousOn_const.sub (continuousOn_id.div_const _)))).mul continuousOn_const).sub
    ((continuousOn_const.add (continuousOn_const.mul hc)).mul hc)

private theorem gapFinal (M : Market) (ha : 0 < M.a) (ht2 : 0 < M.t2)
    (hw0 : 0 < M.w0) (hα : 0 ≤ M.α) (m : ℝ) (hm : 0 < m) :
    revenue M m m - laborCost M m < 0 := by
  have hs := supplyCore M ha ht2
  have h0 : 0 ≤ minSupply M 0 := hs.2.1 (Set.mem_Ici.mpr le_rfl)
  have hspos : 0 < minSupply M m := h0.trans_lt (hs.1 (Set.mem_Ici.mpr le_rfl) hm.le hm)
  have hw : 0 < wage M (minSupply M m) :=
    add_pos_of_pos_of_nonneg hw0 (mul_nonneg hα hspos.le)
  have hr : revenue M m m = 0 := by simp [revenue, invDemand, div_self hm.ne']
  rw [hr]
  exact sub_neg.mpr (mul_pos hw hspos)

private theorem halfPrice (M : Market) (hV : 0 < M.V) (ht2 : 0 < M.t2)
    (m : ℝ) (hm : 0 < m) :
    IsMaxOn (fun p => revenue M m (demandAtPrice M m p)) (Set.Ici 0) (M.V / 2) := by
  have hp : demandAtPrice M m (M.V / 2) = m / 2 := by
    have hhalf : M.V / 2 / M.V = 1 / 2 := by field_simp
    unfold demandAtPrice
    rw [hhalf, min_eq_left (by norm_num : (1:ℝ)/2 ≤ 1)]
    ring
  apply isMaxOn_iff.mpr
  intro p _
  change revenue M m (demandAtPrice M m p) ≤ revenue M m (demandAtPrice M m (M.V / 2))
  rw [hp]
  generalize demandAtPrice M m p = d
  have he : revenue M m (m / 2) - revenue M m d = M.V * M.t2 * (m/2 - d)^2 / m := by
    unfold revenue invDemand
    field_simp
    ring
  apply sub_nonneg.mp
  rw [he]
  exact div_nonneg (mul_nonneg (mul_pos hV ht2).le (sq_nonneg _)) hm.le

theorem solution (M : Market) (ha : 0 < M.a) (_hr0 : 0 ≤ M.r)
    (_hr1 : M.r < 1) (ht2 : 0 < M.t2) (hV : 0 < M.V) (hw0 : 0 < M.w0) (hα : 0 ≤ M.α)
    (m : ℝ) (hm : 0 < m) (hA2 : IsLooseMarket M m) :
    (∃ d : ℝ, 0 < d ∧ IsMaxStableHVEquilibrium M m d) ∧
      ∀ d, IsMaxStableHVEquilibrium M m d → 0 < d := by
  have hpos (d : ℝ) (hd : IsMaxStableHVEquilibrium M m d) : 0 < d := by
    have h := hA2 d hd (M.V / 2) (half_pos hV).le (halfPrice M hV ht2 m hm)
    refine hd.1.1.1.lt_of_ne ?_
    intro he
    rw [← he] at h
    simp only [invDemand, zero_div, sub_zero, mul_one] at h
    exact (half_lt_self hV).not_ge h
  refine ⟨?_, hpos⟩
  let g : ℝ → ℝ := fun x => revenue M m x - laborCost M x
  have hg : ContinuousOn g (Set.Ici 0) := gapContinuous M ha ht2 m
  have hc : ContinuousOn g (Set.Icc 0 m) := hg.mono fun _ hx => hx.1
  have hneg : g m < 0 := gapFinal M ha ht2 hw0 hα m hm
  have hz : g 0 = 0 := by
    have hs := supplyCore M ha ht2
    obtain ⟨x,hx,he⟩ := hs.2.2.2 (Set.mem_Ici.mpr (le_refl (0:ℝ)))
    have h0 : minSupply M 0 = 0 := le_antisymm
      ((hs.1.monotoneOn (Set.mem_Ici.mpr le_rfl) hx hx).trans he.le)
      (hs.2.1 (Set.mem_Ici.mpr le_rfl))
    simp [g, revenue, laborCost, h0]
  let S : Set ℝ := {x ∈ Set.Icc 0 m | 0 ≤ g x}
  have hcl : IsClosed S := isClosed_Icc.isClosed_le continuousOn_const hc
  have hcp : IsCompact S := isCompact_Icc.of_isClosed_subset hcl fun _ h => h.1
  obtain ⟨d,hd⟩ := hcp.exists_isGreatest ⟨0,⟨le_rfl,hm.le⟩,hz.ge⟩
  have hd0 : 0 ≤ d := hd.1.1.1
  have hdm : d ≤ m := hd.1.1.2
  have he : g d = 0 := by
    have hiv := intermediate_value_Icc' hdm (hg.mono fun x hx =>
      (show 0 ≤ x from hd0.trans hx.1))
    obtain ⟨y,hy,hy0⟩ := hiv (show 0 ∈ Set.Icc (g m) (g d) from ⟨hneg.le, hd.1.2⟩)
    have hyd : y = d := le_antisymm (hd.2 ⟨⟨hd0.trans hy.1,hy.2⟩,hy0.ge⟩) hy.1
    exact hyd ▸ hy0
  have hmax : IsMaxStableHVEquilibrium M m d := by
    refine ⟨⟨⟨hd0, hdm, sub_eq_zero.mp he⟩, ?_⟩, ?_⟩
    · rintro ⟨ε,hε,_,hupper,_,hplus⟩
      have ht := lt_add_of_pos_right d hε
      exact ht.not_ge (hd.2 ⟨⟨hd0.trans ht.le,hupper⟩,(sub_pos.mpr hplus).le⟩)
    · intro x hx
      exact hd.2 ⟨⟨hx.1.1, hx.1.2.1⟩, (sub_eq_zero.mpr hx.1.2.2).ge⟩
  exact ⟨d, hpos d hmax, hmax⟩
