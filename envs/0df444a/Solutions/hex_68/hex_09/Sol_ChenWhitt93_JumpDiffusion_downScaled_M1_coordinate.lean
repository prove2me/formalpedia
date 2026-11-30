-- Prove2me | solution 1 for ChenWhitt93.JumpDiffusion.downScaled_M1_coordinate
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T11:14:35.196405+00:00
-- url     : https://prove2.me/submissions/f27c880c-208c-4e74-af9a-5690fcfda51e

import Mathlib
import Definitions.hex_b1.hex_5a.Def_ChenWhitt93_JumpDiffusion_HeavyTraffic
import Theorems.hex_1c.hex_55.Thm_ChenWhitt93_JumpDiffusion_downScaled_at_nonjump

open Filter Topology MeasureTheory
open scoped NNReal

namespace ChenWhitt93.JumpDiffusion

private theorem monotone_left_le (x : ℝ → ℝ) (hm : Monotone x) (a t : ℝ) :
    leftLimFrom a x t ≤ x t := by
  by_cases h : t = a
  · simp [leftLimFrom, h]
  · rw [leftLimFrom, if_neg h]
    exact hm.leftLim_le le_rfl

private theorem le_monotone_left (x : ℝ → ℝ) (hm : Monotone x) (a s t : ℝ)
    (h : s < t) : x s ≤ leftLimFrom a x t := by
  by_cases ha : t = a
  · simpa [leftLimFrom, ha] using hm h.le
  · rw [leftLimFrom, if_neg ha]
    exact hm.le_leftLim h

private theorem completedGraph_mono_iff {x : ℝ → ℝ} (hm : Monotone x)
    {a b : ℝ} {t z : ℝ} :
    (t,z) ∈ completedGraph a b x ↔ t ∈ Set.Icc a b ∧ leftLimFrom a x t ≤ z ∧ z ≤ x t := by
  have hl := monotone_left_le x hm a t
  constructor
  · rintro ⟨ht, θ, hθ, hz⟩
    change z = θ * leftLimFrom a x t + (1 - θ) * x t at hz
    refine ⟨ht, ?_, ?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.2 hθ.2) (sub_nonneg.2 hl)]
    · nlinarith [mul_nonneg hθ.1 (sub_nonneg.2 hl)]
  · rintro ⟨ht, hz₁, hz₂⟩
    refine ⟨ht, ?_⟩
    rcases eq_or_lt_of_le hl with heq | hlt
    · refine ⟨0, by norm_num, ?_⟩
      change z = (0 : ℝ) * leftLimFrom a x t + (1 - 0) * x t
      linarith
    · let θ := (x t - z) / (x t - leftLimFrom a x t)
      have hpos : 0 < x t - leftLimFrom a x t := sub_pos.2 hlt
      refine ⟨θ, ⟨div_nonneg (sub_nonneg.2 hz₂) hpos.le, (div_le_iff₀ hpos).2 ?_⟩, ?_⟩
      · linarith
      · change z = θ * leftLimFrom a x t + (1 - θ) * x t
        have hmul : θ * (x t - leftLimFrom a x t) = x t - z := by
          exact div_mul_cancel₀ _ hpos.ne'
        nlinarith only [hmul]

private theorem graph_point_of_sum {x : ℝ → ℝ} (hm : Monotone x)
    {a b : ℝ} (hab : a ≤ b) (hr : ∀ t ∈ Set.Icc a b, ContinuousWithinAt x (Set.Ici t) t)
    (c : ℝ) (hc : c ∈ Set.Icc (a+x a) (b+x b)) :
    ∃ p ∈ completedGraph a b x, p.1 + p.2 = c := by
  let S := {s : ℝ | s ∈ Set.Icc a b ∧ c ≤ s + x s}
  have hbS : b ∈ S := ⟨⟨hab, le_rfl⟩, hc.2⟩
  have hne : S.Nonempty := ⟨b, hbS⟩
  have hbelow : BddBelow S := ⟨a, fun _ hs => hs.1.1⟩
  let r : ℝ := sInf S
  have har : a ≤ r := le_csInf hne (fun _ hs => hs.1.1)
  have hrb : r ≤ b := csInf_le hbelow hbS
  have hleft : r + leftLimFrom a x r ≤ c := by
    rcases eq_or_lt_of_le har with heq | hlt
    · have hre : r = a := heq.symm
      simpa [leftLimFrom, hre] using hc.1
    · rw [leftLimFrom, if_neg hlt.ne']
      have htend : Tendsto (fun s : ℝ => s + x s) (𝓝[<] r) (𝓝 (r + Function.leftLim x r)) :=
        ((continuous_id.continuousAt : ContinuousAt id r).tendsto.mono_left
          nhdsWithin_le_nhds).add (hm.tendsto_leftLim r)
      apply le_of_tendsto htend
      filter_upwards [Ioo_mem_nhdsLT hlt] with s hs
      apply le_of_lt
      by_contra! he
      exact (not_le_of_gt hs.2) (csInf_le hbelow ⟨⟨hs.1.le, hs.2.le.trans hrb⟩, he⟩)
  have hright : c ≤ r + x r := by
    rcases eq_or_lt_of_le hrb with heq | hlt
    · simpa [heq] using hc.2
    · have htend : Tendsto (fun s : ℝ => s + x s) (𝓝[>] r) (𝓝 (r + x r)) :=
        ((continuous_id.continuousAt : ContinuousAt id r).tendsto.mono_left
          nhdsWithin_le_nhds).add ((hr r ⟨har, hrb⟩).mono Set.Ioi_subset_Ici_self).tendsto
      apply ge_of_tendsto htend
      filter_upwards [Ioo_mem_nhdsGT hlt] with s hs
      obtain ⟨v, hv, hvs⟩ := exists_lt_of_csInf_lt hne hs.1
      exact hv.2.trans (add_le_add hvs.le (hm hvs.le))
  refine ⟨(r,c-r), completedGraph_mono_iff hm |>.2 ⟨⟨har,hrb⟩, ?_, ?_⟩, ?_⟩ <;> linarith

private theorem graph_separated_coordinates {x : ℝ → ℝ} (hm : Monotone x)
    {a b : ℝ} {p q : ℝ × ℝ}
    (hp : p ∈ completedGraph a b x) (hq : q ∈ completedGraph a b x) (ht : p.1 < q.1) :
    p.2 ≤ q.2 := by
  have h₁ := (completedGraph_mono_iff hm (t := p.1) (z := p.2)).1 hp
  have h₂ := (completedGraph_mono_iff hm (t := q.1) (z := q.2)).1 hq
  exact h₁.2.2.trans ((le_monotone_left x hm a p.1 q.1 ht).trans h₂.2.1)

private theorem graph_coordinates_le_of_sum_le {x : ℝ → ℝ} (hm : Monotone x)
    {a b : ℝ} {p q : ℝ × ℝ}
    (hp : p ∈ completedGraph a b x) (hq : q ∈ completedGraph a b x)
    (hs : p.1 + p.2 ≤ q.1 + q.2) :
    p.1 ≤ q.1 ∧ p.2 ≤ q.2 := by
  have htime : p.1 ≤ q.1 := by
    by_contra! h
    linarith [graph_separated_coordinates hm hq hp h]
  refine ⟨htime, ?_⟩
  rcases eq_or_lt_of_le htime with heq | hlt
  · linarith
  · exact graph_separated_coordinates hm hp hq hlt

theorem monotone_graph_has_paramRep {x : ℝ → ℝ} (hm : Monotone x)
    {a b : ℝ} (hab : a < b) (hr : ∀ t ∈ Set.Icc a b, ContinuousWithinAt x (Set.Ici t) t) :
    ∃ r u : ℝ → ℝ, IsParamRep a b x r u ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, r s + u s = (a+x a) + ((b+x b)-(a+x a)) * s) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
        dist (r s,u s) (r v,u v) ≤ ((b+x b)-(a+x a)) * dist s v := by
  classical
  let lo := a+x a
  let hi := b+x b
  have hlt : lo < hi := add_lt_add_of_lt_of_le hab (hm hab.le)
  let c (s : ℝ) := lo + (hi-lo)*s
  have hc (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : c s ∈ Set.Icc lo hi := by
    refine ⟨?_, ?_⟩
    · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hlt.le) hs.1)
    · have := mul_le_of_le_one_right (sub_nonneg.2 hlt.le) hs.2
      dsimp [c]
      linarith
  let point (s : ℝ) : ℝ × ℝ :=
    if hs : s ∈ Set.Icc (0 : ℝ) 1 then (graph_point_of_sum hm hab.le hr (c s) (hc s hs)).choose
    else (a,x a)
  have hpoint (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      point s ∈ completedGraph a b x ∧ (point s).1 + (point s).2 = c s := by
    simpa only [point, dif_pos hs] using (graph_point_of_sum hm hab.le hr (c s) (hc s hs)).choose_spec
  have hinc (s v : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) (hsv : s ≤ v) :
      (point s).1 ≤ (point v).1 ∧ (point s).2 ≤ (point v).2 := by
    apply graph_coordinates_le_of_sum_le hm (hpoint s hs).1 (hpoint v hv).1
    rw [(hpoint s hs).2, (hpoint v hv).2]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hsv (sub_nonneg.2 hlt.le)) lo
  have hdist (s v : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
      dist (point s) (point v) ≤ (hi-lo)*dist s v := by
    wlog hs_le : s ≤ v generalizing s v
    · rw [dist_comm (point s), dist_comm s]
      exact this v s hv hs (le_of_not_ge hs_le)
    have h₁ := (hinc s v hs hv hs_le).1
    have h₂ := (hinc s v hs hv hs_le).2
    have hsum₁ := (hpoint s hs).2
    have hsum₂ := (hpoint v hv).2
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 h₁),
      abs_of_nonpos (sub_nonpos.2 h₂), abs_of_nonpos (sub_nonpos.2 hs_le), max_le_iff]
    dsimp [c] at hsum₁ hsum₂
    constructor <;> linarith
  have hcont : ContinuousOn point (Set.Icc (0 : ℝ) 1) := by
    let K : ℝ≥0 := ⟨hi-lo, sub_nonneg.2 hlt.le⟩
    have hLip : LipschitzOnWith K point (Set.Icc (0 : ℝ) 1) :=
      LipschitzOnWith.of_dist_le_mul fun s hs v hv => hdist s v hs hv
    exact hLip.continuousOn
  refine ⟨fun s => (point s).1, fun s => (point s).2, ⟨hcont.fst, hcont.snd, ?_, ?_⟩, ?_, ?_⟩
  · change point '' Set.Icc (0 : ℝ) 1 = completedGraph a b x
    apply Set.Subset.antisymm
    · rintro _ ⟨s,hs,rfl⟩
      exact (hpoint s hs).1
    · intro p hp
      have hbounds := (completedGraph_mono_iff hm (t := p.1) (z := p.2)).1 hp
      have hl : x a ≤ leftLimFrom a x p.1 := by
        rcases eq_or_lt_of_le hbounds.1.1 with heq | hlt
        · simp [leftLimFrom, heq]
        · exact le_monotone_left x hm a a p.1 hlt
      have hlow : lo ≤ p.1 + p.2 := add_le_add hbounds.1.1 (hl.trans hbounds.2.1)
      have htop : p.1 + p.2 ≤ hi :=
        add_le_add hbounds.1.2 (hbounds.2.2.trans (hm hbounds.1.2))
      have hpos : 0 < hi-lo := sub_pos.2 hlt
      let s := (p.1+p.2-lo)/(hi-lo)
      have hs : s ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.2 hlow) hpos.le, (div_le_iff₀ hpos).2 (by linarith)⟩
      have hcs : c s = p.1+p.2 := by
        dsimp [c, s]
        rw [mul_div_cancel₀ _ hpos.ne']
        ring
      have hsame := (hpoint s hs).2.trans hcs
      have hpq := graph_coordinates_le_of_sum_le hm (hpoint s hs).1 hp hsame.le
      have hqp := graph_coordinates_le_of_sum_le hm hp (hpoint s hs).1 hsame.ge
      exact ⟨s, hs, Prod.ext (le_antisymm hpq.1 hqp.1) (le_antisymm hpq.2 hqp.2)⟩
  · intro s hs v hv hsv
    have hi := hinc s v hs hv hsv
    rcases eq_or_lt_of_le hi.1 with heq | hlt
    · right
      refine ⟨heq, ?_⟩
      change ‖(point s).2 - leftLimFrom a x (point s).1‖ ≤
        ‖(point v).2 - leftLimFrom a x (point v).1‖
      have hs' := ((completedGraph_mono_iff hm (t := (point s).1) (z := (point s).2)).1
        (hpoint s hs).1).2.1
      have hv' := ((completedGraph_mono_iff hm (t := (point v).1) (z := (point v).2)).1
        (hpoint v hv).1).2.1
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hs'),
        abs_of_nonneg (sub_nonneg.2 hv'), heq]
      exact sub_le_sub_right hi.2 _
    · exact Or.inl hlt
  · intro s hs
    exact (hpoint s hs).2
  · intro s hs v hv
    exact hdist s v hs hv

private theorem graph_top {x : ℝ → ℝ} (hm : Monotone x) {a b t : ℝ}
    (ht : t ∈ Set.Icc a b) : (t,x t) ∈ completedGraph a b x :=
  (completedGraph_mono_iff hm).2 ⟨ht, monotone_left_le x hm a t, le_rfl⟩

/-- For monotone paths the ordered completed graph has an arc parameter given by time plus
space. Pointwise convergence on a dense subset and at the endpoints gives uniform convergence
of the normalized graph parametrizations. -/
theorem monotone_M1TendstoOn_of_dense {a b : ℝ} (hab : a < b)
    (xs : ℕ → ℝ → ℝ) (x : ℝ → ℝ) (hmon : ∀ n, Monotone (xs n)) (hm : Monotone x)
    (hrn : ∀ n t, t ∈ Set.Icc a b → ContinuousWithinAt (xs n) (Set.Ici t) t)
    (hr : ∀ t ∈ Set.Icc a b, ContinuousWithinAt x (Set.Ici t) t)
    (ha : Tendsto (fun n => xs n a) atTop (𝓝 (x a)))
    (hb : Tendsto (fun n => xs n b) atTop (𝓝 (x b)))
    (D : Set ℝ) (hdense : Dense D)
    (hD : ∀ t ∈ D, t ∈ Set.Ioo a b → Tendsto (fun n => xs n t) atTop (𝓝 (x t))) :
    M1TendstoOn a b xs x := by
  classical
  let affine (y : ℝ → ℝ) (s : ℝ) := (a + y a) + ((b + y b) - (a + y a)) * s
  choose rₙ uₙ hnRep hnSum hnLip using
    fun n => monotone_graph_has_paramRep (hmon n) hab (hrn n)
  obtain ⟨r,u,hRep,hSum,_⟩ := monotone_graph_has_paramRep hm hab hr
  have hp (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      (r s,u s) ∈ completedGraph a b x := by
    rw [← hRep.2.2.1]
    exact ⟨s,hs,rfl⟩
  have hpn (n : ℕ) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      (rₙ n s,uₙ n s) ∈ completedGraph a b (xs n) := by
    rw [← (hnRep n).2.2.1]
    exact ⟨s,hs,rfl⟩
  have hc (s : ℝ) : Tendsto (fun n => affine (xs n) s) atTop (𝓝 (affine x s)) := by
    exact (tendsto_const_nhds.add ha).add
      (((tendsto_const_nhds.add hb).sub (tendsto_const_nhds.add ha)).mul_const s)
  have ht (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      Tendsto (fun n => rₙ n s) atTop (𝓝 (r s)) := by
    have htime := ((completedGraph_mono_iff hm).1 (hp s hs)).1
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro l hl
      by_cases hla : l < a
      · exact Eventually.of_forall fun n => hla.trans_le
          ((completedGraph_mono_iff (hmon n)).1 (hpn n s hs)).1.1
      have hnempty : (Set.Ioo l (r s)).Nonempty := Set.nonempty_Ioo.2 hl
      obtain ⟨v,hv,hvD⟩ := hdense.inter_open_nonempty _ isOpen_Ioo hnempty
      have hvab : v ∈ Set.Ioo a b := ⟨(le_of_not_gt hla).trans_lt hv.1, hv.2.trans_le htime.2⟩
      have hlim := graph_separated_coordinates hm (graph_top hm ⟨hvab.1.le,hvab.2.le⟩) (hp s hs) hv.2
      have hcl : v + x v < affine x s := by
        rw [← (show r s + u s = affine x s from hSum s hs)]
        exact add_lt_add_of_lt_of_le hv.2 hlim
      filter_upwards [((tendsto_const_nhds.add (hD v hvD hvab)).eventually_lt (hc s) hcl)]
        with n hn
      have hns : v + xs n v ≤ rₙ n s + uₙ n s := by
        rw [hnSum n s hs]
        exact hn.le
      exact hv.1.trans_le (graph_coordinates_le_of_sum_le (hmon n)
        (graph_top (hmon n) ⟨hvab.1.le,hvab.2.le⟩) (hpn n s hs) hns).1
    · intro l hl
      by_cases hbl : b < l
      · exact Eventually.of_forall fun n =>
          ((completedGraph_mono_iff (hmon n)).1 (hpn n s hs)).1.2.trans_lt hbl
      have hnempty : (Set.Ioo (r s) l).Nonempty := Set.nonempty_Ioo.2 hl
      obtain ⟨v,hv,hvD⟩ := hdense.inter_open_nonempty _ isOpen_Ioo hnempty
      have hvab : v ∈ Set.Ioo a b := ⟨htime.1.trans_lt hv.1, hv.2.trans_le (le_of_not_gt hbl)⟩
      have hlim := graph_separated_coordinates hm (hp s hs) (graph_top hm ⟨hvab.1.le,hvab.2.le⟩) hv.1
      have hcu : affine x s < v + x v := by
        rw [← (show r s + u s = affine x s from hSum s hs)]
        exact add_lt_add_of_lt_of_le hv.1 hlim
      filter_upwards [((hc s).eventually_lt (tendsto_const_nhds.add (hD v hvD hvab)) hcu)]
        with n hn
      have hns : rₙ n s + uₙ n s ≤ v + xs n v := by
        rw [hnSum n s hs]
        exact hn.le
      exact (graph_coordinates_le_of_sum_le (hmon n) (hpn n s hs)
        (graph_top (hmon n) ⟨hvab.1.le,hvab.2.le⟩) hns).1.trans_lt hv.2
  let J := Set.Icc (0 : ℝ) 1
  let : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  let f (n : ℕ) (s : J) := (rₙ n s, uₙ n s)
  let g (s : J) := (r s, u s)
  have hpt : Tendsto f atTop (𝓝 g) := by
    apply tendsto_pi_nhds.2
    intro s
    refine (ht s s.2).prodMk_nhds ?_
    have h := (hc s).sub (ht s s.2)
    have he : affine x s - r s = u s := by linarith [hSum s s.2]
    rw [he] at h
    apply h.congr'
    exact Eventually.of_forall fun n => by dsimp; linarith [hnSum n s s.2]
  have hconstants : BddAbove (Set.range (fun n => (b+xs n b)-(a+xs n a))) :=
    ((tendsto_const_nhds.add hb).sub (tendsto_const_nhds.add ha)).bddAbove_range
  obtain ⟨K,hK⟩ := hconstants
  have hKpos : 0 < K :=
    (sub_pos.2 (add_lt_add_of_lt_of_le hab (hmon 0 hab.le))).trans_le (hK (Set.mem_range_self 0))
  have heq : UniformEquicontinuous f := by
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    refine ⟨ε/K, div_pos hε hKpos, fun s v hsv n => ?_⟩
    have hLip := hnLip n s s.2 v v.2
    have hnK := hK (Set.mem_range_self n)
    have hdist : dist (f n s) (f n v) ≤ K * dist s v :=
      hLip.trans (mul_le_mul_of_nonneg_right hnK dist_nonneg)
    have hlt := (lt_div_iff₀ hKpos).mp hsv
    exact hdist.trans_lt (by simpa [mul_comm] using hlt)
  have hu := (heq.equicontinuous.tendsto_uniformFun_iff_pi atTop g).2 hpt
  rw [UniformFun.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff] at hu
  intro ε hε
  filter_upwards [hu ε hε] with n hn
  refine ⟨rₙ n,uₙ n,r,u,hnRep n,hRep,?_⟩
  intro s hs
  have h := hn ⟨s,hs⟩
  change dist (r s,u s) (rₙ n s,uₙ n s) < ε at h
  rw [dist_comm (r s,u s), Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at h
  simpa [Real.norm_eq_abs] using And.comm.mp h

/-- The cumulative volume of a fixed set over nonnegative times is nondecreasing and
1-Lipschitz. The bound also holds for sets given by an outer measure. -/
theorem cumulativeVolume_monotone_lipschitz (S : Set ℝ) :
    let y (t : ℝ) := volume.real (Set.Icc 0 t ∩ S)
    Monotone y ∧ LipschitzWith 1 y := by
  let A (t : ℝ) := Set.Icc 0 t ∩ S
  change Monotone (fun t => volume.real (A t)) ∧ LipschitzWith 1 (fun t => volume.real (A t))
  have hfinite (t : ℝ) : volume (A t) ≠ ⊤ := by
    have hle : volume (A t) ≤ volume (Set.Icc 0 t) := measure_mono Set.inter_subset_left
    exact ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) hle
  have hmono : Monotone (fun t => volume.real (A t)) := by
    intro s t hst
    exact measureReal_mono (fun _ hx => ⟨⟨hx.1.1, hx.1.2.trans hst⟩, hx.2⟩) (hfinite t)
  have hinc (s t : ℝ) (hst : s ≤ t) : volume.real (A t) ≤ volume.real (A s) + (t-s) := by
    have hsub : A t ⊆ A s ∪ Set.Ioc s t := by
      intro v hv
      by_cases hs : v ≤ s
      · exact Or.inl ⟨⟨hv.1.1,hs⟩,hv.2⟩
      · exact Or.inr ⟨lt_of_not_ge hs,hv.1.2⟩
    have hfinUnion : volume (A s ∪ Set.Ioc s t) ≠ ⊤ := by
      apply ne_top_of_le_ne_top _ (measure_union_le _ _)
      simp [hfinite, Real.volume_Ioc]
    calc
      volume.real (A t) ≤ volume.real (A s ∪ Set.Ioc s t) := measureReal_mono hsub hfinUnion
      _ ≤ volume.real (A s) + volume.real (Set.Ioc s t) := measureReal_union_le _ _
      _ = volume.real (A s) + (t-s) := by rw [Real.volume_real_Ioc_of_le hst]
  refine ⟨hmono, LipschitzWith.of_dist_le_mul fun s t => ?_⟩
  change dist (volume.real (A s)) (volume.real (A t)) ≤ (1 : ℝ) * dist s t
  wlog hst : s ≤ t generalizing s t
  · simpa only [dist_comm] using this t s (le_of_not_ge hst)
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 (hmono hst)),
    abs_of_nonpos (sub_nonpos.2 hst), one_mul]
  linarith [hinc s t hst]

/-- Cumulative down time is nondecreasing and 1-Lipschitz. -/
theorem downTime_monotone_lipschitz {J : ℕ} (I : Interruptions J) (j : Fin J) :
    Monotone (I.downTime j) ∧ LipschitzWith 1 (I.downTime j) :=
  cumulativeVolume_monotone_lipschitz {s | I.IsDown j s}

theorem downScaled_monotone_continuous {J : ℕ} (I : Interruptions J) (j : Fin J) (n : ℕ) :
    Monotone (fun t => downScaled I n t j) ∧ Continuous (fun t => downScaled I n t j) := by
  have h := downTime_monotone_lipschitz I j
  refine ⟨?_, ?_⟩
  · intro s t hst
    exact div_le_div_of_nonneg_right (h.1 (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n)))
      (Real.sqrt_nonneg _)
  · exact (h.2.continuous.comp (continuous_const.mul continuous_id)).div_const _

private theorem countHat_eq_cut {J : ℕ} (u : Fin J → ℕ → ℝ) (j : Fin J)
    (hu : ∀ k, 0 ≤ u j k) {m : ℕ} {t : ℝ}
    (hlo : (∑ k ∈ Finset.range m, u j k) ≤ t)
    (hhi : t < ∑ k ∈ Finset.range (m+1), u j k) :
    countHat u j t = m := by
  have hmono : Monotone (fun m => ∑ k ∈ Finset.range m, u j k) := by
    apply monotone_nat_of_le_succ
    intro k
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (hu k)
  have hupper : ∀ v : ℕ, (∑ k ∈ Finset.range v, u j k) ≤ t → v ≤ m := by
    intro v hv
    by_contra! hmv
    exact (not_le_of_gt (hhi.trans_le (hmono (Nat.succ_le_of_lt hmv)))) hv
  unfold countHat
  exact le_antisymm (csSup_le ⟨m,hlo⟩ hupper) (le_csSup ⟨m,hupper⟩ hlo)

private theorem exists_countHat_cut {J : ℕ} (u : Fin J → ℕ → ℝ) (j : Fin J)
    (hsum : Tendsto (fun m => ∑ k ∈ Finset.range m, u j k) atTop atTop)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ m : ℕ, (∑ k ∈ Finset.range m, u j k) ≤ t ∧
      t < ∑ k ∈ Finset.range (m+1), u j k := by
  obtain ⟨l,hl⟩ := (hsum.eventually_gt_atTop t).exists
  have hex : ∃ l : ℕ, t < ∑ k ∈ Finset.range l, u j k := ⟨l,hl⟩
  have hfind := Nat.find_spec hex
  cases hm : Nat.find hex with
  | zero => simp [hm, not_lt_of_ge ht] at hfind
  | succ m =>
    exact ⟨m, le_of_not_gt (Nat.find_min hex (by omega)), by simpa only [hm] using hfind⟩

private theorem positive_set_cut_bdd {J : ℕ} (u : Fin J → ℕ → ℝ) (j : Fin J) (t : ℝ)
    (hsum : Tendsto (fun m => ∑ k ∈ Finset.range m, u j k) atTop atTop) :
    BddAbove {m | (∑ k ∈ Finset.range m, u j k) ≤ t} := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 (hsum.eventually_gt_atTop t)
  exact ⟨m,fun v hv => le_of_not_ge fun hmv => (not_le_of_gt (hm v hmv)) hv⟩

/-- With nonnegative durations the limit down time is nondecreasing and is locally constant
to the right at every nonnegative time. -/
theorem downHat_mono_right {J : ℕ} (u d : Fin J → ℕ → ℝ) (j : Fin J)
    (hu : ∀ k, 0 ≤ u j k) (hd : ∀ k, 0 ≤ d j k)
    (hsum : Tendsto (fun m => ∑ k ∈ Finset.range m, u j k) atTop atTop) :
    Monotone (fun t => downHat u d t j) ∧
      ∀ t, 0 ≤ t → ContinuousWithinAt (fun s => downHat u d s j) (Set.Ici t) t := by
  have hnonneg (t : ℝ) : 0 ≤ downHat u d t j := Finset.sum_nonneg fun k _ => hd k
  constructor
  · intro s t hst
    by_cases hs : 0 ≤ s
    · have hne : {m : ℕ | (∑ k ∈ Finset.range m, u j k) ≤ s}.Nonempty := ⟨0,by simpa using hs⟩
      have ht : countHat u j s ≤ countHat u j t :=
        csSup_le_csSup (positive_set_cut_bdd u j t hsum) hne (fun _ hv => hv.trans hst)
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.2 ht) (fun k _ _ => hd k)
    · have hempty : {m : ℕ | (∑ k ∈ Finset.range m, u j k) ≤ s} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        intro m hm
        exact hs ((Finset.sum_nonneg fun k _ => hu k).trans hm)
      simpa [downHat, countHat, hempty]
        using hnonneg t
  · intro t ht
    obtain ⟨m,hlo,hhi⟩ := exists_countHat_cut u j hsum ht
    have hcount := countHat_eq_cut u j hu hlo hhi
    apply continuousWithinAt_const.congr_of_eventuallyEq (f := fun _ => downHat u d t j)
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hhi), self_mem_nhdsWithin] with s h₁ h₂
      have hc := countHat_eq_cut u j hu (hlo.trans h₂) h₁
      simp only [downHat, hc, hcount]
    · rfl

private theorem monotone_convergence_at_continuity {xs : ℕ → ℝ → ℝ} {x : ℝ → ℝ}
    (hmon : ∀ n, Monotone (xs n)) (D : Set ℝ) (hdense : Dense D)
    (hD : ∀ s ∈ D, 0 < s → Tendsto (fun n => xs n s) atTop (𝓝 (x s)))
    {t : ℝ} (ht : 0 < t) (hct : ContinuousAt x t) :
    Tendsto (fun n => xs n t) atTop (𝓝 (x t)) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro l hl
    have hnb : {s | l < x s} ∈ 𝓝 t := hct.tendsto (Ioi_mem_nhds hl)
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.1 hnb
    have hlt : max 0 (t-r) < t := max_lt ht (by linarith)
    obtain ⟨s,hs,hsD⟩ := hdense.inter_open_nonempty _ isOpen_Ioo (Set.nonempty_Ioo.2 hlt)
    have hs0 : 0 < s := (le_max_left _ _).trans_lt hs.1
    have hst : s < t := hs.2
    have hdist : s ∈ Metric.ball t r := by
      change dist s t < r
      rw [Real.dist_eq, abs_of_neg (sub_neg.2 hst)]
      have := (le_max_right 0 (t-r)).trans_lt hs.1
      linarith
    filter_upwards [(hD s hsD hs0).eventually_const_lt (hball hdist)] with n hn
    exact hn.trans_le (hmon n hst.le)
  · intro l hl
    have hnb : {s | x s < l} ∈ 𝓝 t := hct.tendsto (Iio_mem_nhds hl)
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.1 hnb
    have hlt : t < t+r := lt_add_of_pos_right _ hr
    obtain ⟨s,hs,hsD⟩ := hdense.inter_open_nonempty _ isOpen_Ioo (Set.nonempty_Ioo.2 hlt)
    have hst : t < s := hs.1
    have hs0 : 0 < s := ht.trans hst
    have hdist : s ∈ Metric.ball t r := by
      change dist s t < r
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 hst)]
      have : s < t+r := hs.2
      linarith
    filter_upwards [(hD s hsD hs0).eventually_lt_const (hball hdist)] with n hn
    exact (hmon n hst.le).trans_lt hn

/-- The one-coordinate pathwise version of the cumulative downtime limit. -/
theorem downScaled_M1_coordinate {J : ℕ} (I : ℕ → Interruptions J)
    (u d : Fin J → ℕ → ℝ) (hI : ∀ n, (I n).IsValid)
    (hconv : ∀ j k, Tendsto (fun n => (I n).up j k / (n : ℝ)) atTop (𝓝 (u j k)) ∧
      Tendsto (fun n => (I n).down j k / Real.sqrt n) atTop (𝓝 (d j k)))
    (j : Fin J) (hsum : Tendsto (fun m => ∑ k ∈ Finset.range m, u j k) atTop atTop) :
    M1Tendsto (fun n t => downScaled (I n) n t j) (fun t => downHat u d t j) := by
  let D := (Set.range fun m : ℕ => ∑ k ∈ Finset.range (m+1), u j k)ᶜ
  have hD : Dense D := Set.Countable.dense_compl ℝ (Set.countable_range _)
  have hu (k : ℕ) : 0 ≤ u j k :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (hconv j k).1
      (fun n => div_nonneg ((hI n).1 j k).1 (Nat.cast_nonneg n))
  have hd (k : ℕ) : 0 ≤ d j k :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (hconv j k).2
      (fun n => div_nonneg ((hI n).1 j k).2 (Real.sqrt_nonneg _))
  obtain ⟨hm,hr⟩ := downHat_mono_right u d j hu hd hsum
  have hn (n : ℕ) := downScaled_monotone_continuous (I n) j n
  have hconvD (t : ℝ) (htD : t ∈ D) (ht : 0 < t) :
      Tendsto (fun n => downScaled (I n) n t j) atTop (𝓝 (downHat u d t j)) := by
    apply downScaled_at_nonjump I u d hI hconv j hsum t ht
    intro m h
    exact htD ⟨m,h.symm⟩
  refine ⟨?_,?_,?_⟩
  · intro n t _
    exact ⟨(hn n).2.continuousAt.continuousWithinAt,
      ⟨_, (hn n).2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩⟩
  · intro t ht
    exact ⟨hr t ht.le, ⟨_,hm.tendsto_leftLim t⟩⟩
  · intro a b ha hab hca hcb
    have hb : 0 < b := ha.trans hab
    apply monotone_M1TendstoOn_of_dense hab _ _ (fun n => (hn n).1) hm
      (fun n _ _ => (hn n).2.continuousAt.continuousWithinAt)
      (fun _ hx => hr _ (ha.le.trans hx.1))
      (monotone_convergence_at_continuity (fun n => (hn n).1) D hD hconvD ha hca)
      (monotone_convergence_at_continuity (fun n => (hn n).1) D hD hconvD hb hcb) D hD
    intro t htD htab
    exact hconvD t htD (ha.trans htab.1)

end ChenWhitt93.JumpDiffusion

theorem solution {J : ℕ} (I : ℕ → ChenWhitt93.JumpDiffusion.Interruptions J)
    (u d : Fin J → ℕ → ℝ) (hI : ∀ n, (I n).IsValid)
    (hconv : ∀ j k, Tendsto (fun n => (I n).up j k / (n : ℝ)) atTop (𝓝 (u j k)) ∧
      Tendsto (fun n => (I n).down j k / Real.sqrt n) atTop (𝓝 (d j k)))
    (j : Fin J) (hsum : Tendsto (fun m => ∑ k ∈ Finset.range m, u j k) atTop atTop) :
    ChenWhitt93.JumpDiffusion.M1Tendsto (fun n t => ChenWhitt93.JumpDiffusion.downScaled (I n) n t j) (fun t => ChenWhitt93.JumpDiffusion.downHat u d t j) :=
  ChenWhitt93.JumpDiffusion.downScaled_M1_coordinate I u d hI hconv j hsum
