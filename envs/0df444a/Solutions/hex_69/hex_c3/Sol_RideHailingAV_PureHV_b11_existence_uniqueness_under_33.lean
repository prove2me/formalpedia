-- Prove2me | solution 1 for RideHailingAV.PureHV.b11_existence_uniqueness_under_33
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-16T11:40:03.653748+00:00
-- url     : https://prove2.me/submissions/6eddf7b9-b2ea-4f6e-9474-76a53b1194f0

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Order.MonotoneContinuity
import Definitions.hex_89.hex_e6.Def_RideHailingAV_PureHV_Market
import Definitions.hex_c5.hex_d1.Def_RideHailingAV_PureHV_IsMaxStableHVEquilibrium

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

private theorem gapCore (M : Market) (ha : 0 < M.a)
    (ht2 : 0 < M.t2) (hV : 0 < M.V) (hw0 : 0 < M.w0) (hα : 0 ≤ M.α) (m : ℝ) (hm : 0 < m) :
    StrictAntiOn (fun d => revenue M m d - laborCost M d) (Set.Icc (m / 2) m) ∧
      ∀ d₁ ∈ Set.Icc (m / 2) m, ∀ d₂ ∈ Set.Icc (m / 2) m,
        revenue M m d₁ = laborCost M d₁ → revenue M m d₂ = laborCost M d₂ → d₁ = d₂ := by
  have hs := supplyCore M ha ht2
  have hg : StrictAntiOn (fun d => revenue M m d - laborCost M d) (Set.Icc (m / 2) m) := by
    intro x hx y _ hxy
    have hx0 : 0 ≤ x := (half_pos hm).le.trans hx.1
    have hy0 := hx0.trans hxy.le
    have hr : revenue M m y < revenue M m x := by
      have h1 : 0 < x + y - m := by linarith only [hx.1, hxy]
      have h2 : 0 < M.V * M.t2 * (y - x) * (x + y - m) / m :=
        div_pos (mul_pos (mul_pos (mul_pos hV ht2) (sub_pos.mpr hxy)) h1) hm
      have h3 : revenue M m x - revenue M m y =
          M.V * M.t2 * (y - x) * (x + y - m) / m := by
        unfold revenue invDemand
        field_simp
        ring
      exact sub_pos.mp (h3.symm ▸ h2 : 0 < revenue M m x - revenue M m y)
    have hsx : 0 ≤ minSupply M x := hs.2.1 hx0
    have hsy : 0 ≤ minSupply M y := hs.2.1 hy0
    have hsn := (hs.1 hx0 hy0 hxy).le
    have hw : wage M (minSupply M x) ≤ wage M (minSupply M y) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hsn hα) _
    have hc : laborCost M x ≤ laborCost M y :=
      mul_le_mul hw hsn hsx (add_nonneg hw0.le (mul_nonneg hα hsy))
    linarith only [hr, hc]
  refine ⟨hg, ?_⟩
  intro x hx y hy he1 he2
  apply hg.injOn hx hy
  exact (sub_eq_zero.mpr he1).trans (sub_eq_zero.mpr he2).symm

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

theorem solution (M : Market) (ha : 0 < M.a) (_hr0 : 0 ≤ M.r) (_hr1 : M.r < 1)
    (ht2 : 0 < M.t2) (hV : 0 < M.V) (hw0 : 0 < M.w0) (hα : 0 ≤ M.α)
    (m : ℝ) (hm : 0 < m) (h33 : laborCost M (m / 2) < revenue M m (m / 2)) :
    ∃ d : ℝ, m / 2 < d ∧ d < m ∧ IsMaxStableHVEquilibrium M m d ∧
      (∀ d' ∈ Set.Icc (m / 2) m, revenue M m d' = laborCost M d' → d' = d) ∧
      ∀ d', IsMaxStableHVEquilibrium M m d' → d' = d := by
  have hg := gapCore M ha ht2 hV hw0 hα m hm
  have hc := gapContinuous M ha ht2 m
  have hneg := gapFinal M ha ht2 hw0 hα m hm
  have hpos := half_pos hm
  have hiv := intermediate_value_Icc' (half_lt_self hm).le
    (hc.mono fun x hx => (show 0 ≤ x from hpos.le.trans hx.1))
  obtain ⟨d, hd, he⟩ := hiv (show 0 ∈ Set.Icc _ _ from ⟨hneg.le, (sub_pos.mpr h33).le⟩)
  change revenue M m d - laborCost M d = 0 at he
  have heq := sub_eq_zero.mp he
  have hdl : m / 2 < d := hd.1.lt_of_ne (by
    intro h
    rw [← h] at heq
    exact h33.ne heq.symm)
  have hdu : d < m := hd.2.lt_of_ne (by
    intro h
    rw [h] at he
    exact hneg.ne he)
  have uniq (x : ℝ) (hx : x ∈ Set.Icc (m/2) m)
      (hx' : revenue M m x = laborCost M x) := hg.2 x hx d hd hx' heq
  have hstable : IsStableHVEquilibrium M m d := by
    refine ⟨⟨(hpos.trans hdl).le, hdu.le, heq⟩, ?_⟩
    rintro ⟨ε,hε,_,hupper,_,hplus⟩
    have hlt := lt_add_of_pos_right d hε
    have hcontra := hg.1 hd (show d + ε ∈ Set.Icc (m/2) m from
      ⟨hd.1.trans hlt.le, hupper⟩) hlt
    exact (not_lt_of_ge (show revenue M m d - laborCost M d ≤
        revenue M m (d + ε) - laborCost M (d + ε) from he.le.trans (sub_pos.mpr hplus).le)) hcontra
  have hmax : IsMaxStableHVEquilibrium M m d := by
    refine ⟨hstable, ?_⟩
    intro x hx
    by_contra! hlt
    exact hlt.ne (uniq x ⟨hd.1.trans hlt.le, hx.1.2.1⟩ hx.1.2.2).symm
  exact ⟨d, hdl, hdu, hmax, uniq, fun x hx => le_antisymm (hmax.2 x hx.1) (hx.2 d hstable)⟩
