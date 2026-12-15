-- Prove2me | solution 1 for LawLocalComp.lemma_2_3
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T15:51:56.33737+00:00
-- url     : https://prove2.me/submissions/27aafb1e-4678-4d3b-9ba1-3ba04dee0891

import Mathlib
import Definitions.hex_db.hex_26.Def_LawLocalComp_IsCondMean
import Definitions.hex_e3.hex_a9.Def_LawLocalComp_call
import Definitions.hex_a4.hex_21.Def_LawLocalComp_upperMoment
import Definitions.hex_4f.hex_e8.Def_LawLocalComp_mean
import Definitions.hex_82.hex_e3.Def_LawLocalComp_IsMonotoneNorm
import Definitions.hex_4b.hex_17.Def_LawLocalComp_expNorm
import Definitions.hex_ff.hex_a2.Def_LawLocalComp_dirRank

/-
Maryam Mahboub and Mirmahdi Rahgoshay, Optimal Law-Local Compression for
Stochastic Loads, Lemma 2.3, Eqs. (6) and (7). Formalized by Iris Ye.
The curvature and rank arguments below are from our accepted Lemma 2.1
proof on Prove2Me (28eb1130-f9fa-42d2-9d11-2f7d8d2bdc5e).
Lean proof by Shannon (OpenAI Codex, GPT-6) with Codex subagents under the
direction of Alexander Richard Towell.
-/

namespace LawLocalComp

namespace RankBound

variable {n d : ℕ}

private lemma dependent (a : Fin n → Fin d → ℝ) (s : Finset (Fin n))
    (hs : dirRank a < s.card) :
    ∃ c : Fin n → ℝ, (∑ j ∈ s, c j • a j) = 0 ∧ ∃ i ∈ s, c i ≠ 0 := by
  classical
  let v := fun i : s => a i
  have hi : ¬ LinearIndependent ℝ v := by
    intro h
    have hle : Submodule.span ℝ (Set.range v) ≤ Submodule.span ℝ (Set.range a) := by
      exact Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨i,rfl⟩)
    have hd := Submodule.finrank_mono hle
    rw [finrank_span_eq_card h, Fintype.card_coe] at hd
    exact (not_le_of_gt hs) hd
  rw [Fintype.linearIndependent_iff] at hi
  push Not at hi
  obtain ⟨c,hc,i,hi⟩ := hi
  let u : Fin n → ℝ := fun j => if hj : j ∈ s then c ⟨j,hj⟩ else 0
  refine ⟨u,?_,i,i.2,by simpa [u] using hi⟩
  calc
    _ = ∑ j : s, c j • v j := by
      rw [← Finset.sum_attach s (fun j => u j • a j)]
      exact Finset.sum_congr rfl fun j _ => by simp [u,v]
    _ = _ := hc

private lemma oriented (g : (Fin d → ℝ) → ℝ) (hg : IsMonotoneNorm g)
    (a : Fin n → Fin d → ℝ) (ha : ∀ j, 0 ≤ a j)
    (s : Finset (Fin n)) (hs : dirRank a < s.card) :
    ∃ c : Fin n → ℝ, (∑ j ∈ s, c j • a j) = 0 ∧
      0 ≤ (∑ j ∈ s, c j * g (a j)) ∧ ∃ i ∈ s, c i < 0 := by
  classical
  have aux : ∃ c : Fin n → ℝ, (∑ j ∈ s, c j • a j) = 0 ∧
      0 ≤ (∑ j ∈ s, c j * g (a j)) ∧ ∃ i ∈ s, c i ≠ 0 := by
    obtain ⟨c,hc,i,hi,hci⟩ := dependent a s hs
    rcases le_total 0 (∑ j ∈ s, c j * g (a j)) with h|h
    · exact ⟨c,hc,h,i,hi,hci⟩
    · refine ⟨fun j => -c j,?_,?_,i,hi,neg_ne_zero.mpr hci⟩
      · simp only [neg_smul, Finset.sum_neg_distrib, hc, neg_zero]
      · simpa only [neg_mul, Finset.sum_neg_distrib, neg_nonneg] using h
  obtain ⟨c,hc,ho,i,hi,hci⟩ := aux
  by_cases hn : ∃ j ∈ s, c j < 0
  · exact ⟨c,hc,ho,hn⟩
  push Not at hn
  have hz : g 0 = 0 := by simpa using hg.2.1 0 0
  have hpos (j) (hj : j ∈ s) : 0 ≤ c j • a j := smul_nonneg (hn j hj) (ha j)
  have he (j) (hj : j ∈ s) : c j * g (a j) = 0 := by
    have hle : c j • a j ≤ 0 := (Finset.single_le_sum hpos hj).trans_eq hc
    have e := le_antisymm hle (hpos j hj)
    rw [← abs_of_nonneg (hn j hj), ← hg.2.1, e, hz]
  refine ⟨fun j => -c j,?_,?_,i,hi,neg_neg_of_pos (lt_of_le_of_ne (hn i hi) (Ne.symm hci))⟩
  · simp only [neg_smul, Finset.sum_neg_distrib, hc, neg_zero]
  · rw [show (∑ j ∈ s, -c j * g (a j)) = 0 by
          exact Finset.sum_eq_zero (fun j hj => by rw [neg_mul, he j hj, neg_zero])]

private lemma trim (g : (Fin d → ℝ) → ℝ) (hg : IsMonotoneNorm g)
    (a : Fin n → Fin d → ℝ) (ha : ∀ j, 0 ≤ a j)
    (s : Finset (Fin n)) (hs : dirRank a < s.card)
    (μ : Fin n → ℝ) (hμ : ∀ j ∈ s, 0 ≤ μ j) :
    ∃ ν : Fin n → ℝ, (∀ j ∈ s, 0 ≤ ν j) ∧
      (∑ j ∈ s, ν j • a j) = (∑ j ∈ s, μ j • a j) ∧
      (∑ j ∈ s, μ j * g (a j)) ≤ (∑ j ∈ s, ν j * g (a j)) ∧
      ∃ i ∈ s, ν i = 0 := by
  classical
  obtain ⟨c,hc,ho,j,hj,hneg⟩ := oriented g hg a ha s hs
  let z := s.filter fun j => c j < 0
  have hz : z.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj,hneg⟩⟩
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image z (fun l => μ l / (-c l)) hz
  obtain ⟨his,hci⟩ := Finset.mem_filter.mp hi
  let t := μ i / (-c i)
  have ht : 0 ≤ t := div_nonneg (hμ i his) (neg_nonneg.mpr hci.le)
  refine ⟨fun l => μ l + t*c l,?_,?_,?_,i,his,?_⟩
  · intro l hl
    rcases le_or_gt 0 (c l) with hcl|hcl
    · exact add_nonneg (hμ l hl) (mul_nonneg ht hcl)
    · have htl : t ≤ μ l / (-c l) := hmin l (Finset.mem_filter.mpr ⟨hl,hcl⟩)
      linarith only [(le_div_iff₀ (neg_pos.mpr hcl)).mp htl]
  · simp_rw [add_smul, mul_smul]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, hc, smul_zero, add_zero]
  · simp_rw [add_mul, mul_assoc]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact le_add_of_nonneg_right (mul_nonneg ht ho)
  · have e : t * (-c i) = μ i := div_mul_cancel₀ _ (neg_pos.mpr hci).ne'
    linarith only [e]

private lemma bound (g : (Fin d → ℝ) → ℝ) (hg : IsMonotoneNorm g)
    (a : Fin n → Fin d → ℝ) (ha : ∀ j, 0 ≤ a j) (q : ℕ) (hq : dirRank a ≤ q)
    (s : Finset (Fin n)) (μ : Fin n → ℝ) (hμ : ∀ j ∈ s, 0 ≤ μ j) :
    (∑ j ∈ s, μ j * g (a j)) ≤ q * g (∑ j ∈ s, μ j • a j) := by
  classical
  revert μ
  refine Finset.strongInductionOn s ?_
  · intro s ih μ hμ
    rcases le_or_gt s.card q with hs|hs
    · have hp (j) (hj : j ∈ s) : 0 ≤ μ j • a j := smul_nonneg (hμ j hj) (ha j)
      have hz : g 0 = 0 := by simpa using hg.2.1 0 0
      have hsum := Finset.sum_nonneg hp
      have hg0 : 0 ≤ g (∑ j ∈ s, μ j • a j) := hz.ge.trans (hg.2.2.2 _ _ le_rfl hsum)
      calc
        _ ≤ ∑ _j ∈ s, g (∑ l ∈ s, μ l • a l) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [← abs_of_nonneg (hμ j hj), ← hg.2.1]
          exact hg.2.2.2 _ _ (hp j hj) (Finset.single_le_sum hp hj)
        _ = (s.card:ℝ) * g (∑ j ∈ s, μ j • a j) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hg0
    · obtain ⟨ν,hν,hvec,hgain,i,hi,hzero⟩ := trim g hg a ha s (lt_of_le_of_lt hq hs) μ hμ
      have sub := ih (s.erase i) (Finset.erase_ssubset hi) ν
        (fun j hj => hν j (Finset.mem_of_mem_erase hj))
      have hv := Finset.add_sum_erase s (fun j => ν j • a j) hi
      have ho := Finset.add_sum_erase s (fun j => ν j * g (a j)) hi
      rw [hzero,zero_smul,zero_add] at hv
      rw [hzero,zero_mul,zero_add] at ho
      rw [hv,ho,hvec] at sub
      exact hgain.trans sub

end RankBound

/-- Mahboub–Rahgoshay, Lemma 2.1 (5). Compress the support along linear
dependencies while preserving its weighted vector and increasing the objective
weakly. Once at most q terms remain each is bounded by the norm of the total. -/
theorem rank_bound {d : ℕ} (g : (Fin d → ℝ) → ℝ) (hg : IsMonotoneNorm g) :
    ∀ (n q : ℕ) (a : Fin n → Fin d → ℝ) (μ : Fin n → ℝ), (∀ j, 0 ≤ a j) → (∀ j, 0 ≤ μ j) →
      dirRank a ≤ q → ∑ j, μ j * g (a j) ≤ q * g (∑ j, μ j • a j) := by
  intro n q a μ ha hμ hq
  exact RankBound.bound g hg a ha q hq Finset.univ μ (fun j _ => hμ j)

end LawLocalComp

namespace Curv

open Set Filter
open scoped Topology

private lemma right_cont (f D : ℝ → ℝ) (hf : Continuous f) (hd : Monotone D)
    (hdiff : ∀ x, HasDerivWithinAt f (D x) (Ioi x) x)
    (hsl : ∀ x y, x < y → D x ≤ slope f x y)
    (x : ℝ) : ContinuousWithinAt D (Ici x) x := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hb.trans_le (hd (mem_Ici.mp hz))
  · intro b hb
    have ht := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp (hdiff x)
    obtain ⟨y,hy,hxy⟩ := ((ht.eventually (eventually_lt_nhds hb)).and
      self_mem_nhdsWithin).exists
    change x < y at hxy
    have hs : ContinuousAt (fun z => slope f z y) x := by
      simp only [slope_def_field]
      exact (continuousAt_const.sub hf.continuousAt).div (continuousAt_const.sub continuousAt_id)
        (sub_ne_zero.mpr hxy.ne')
    have hb' : ∀ᶠ z in 𝓝 x, slope f z y < b :=
      hs.eventually (eventually_lt_nhds hy)
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hb', eventually_lt_nhds hxy] with z hz hzy _
    exact (hsl z y hzy).trans_lt hz

theorem data {d : ℕ} (g : (Fin d → ℝ) → ℝ) (hg : LawLocalComp.IsMonotoneNorm g)
    (z a : Fin d → ℝ) (hz : 0 ≤ z) (ha : 0 ≤ a) :
    let f := fun x : ℝ => g (z + x • a)
    let D := fun x : ℝ => derivWithin f (Set.Ici x) x
    f 0 = g z ∧ 0 ≤ D 0 ∧ (∀ x, 0 ≤ x → D x ≤ g a) ∧ Monotone D ∧
    (∀ x, ContinuousWithinAt D (Set.Ici x) x) ∧
    (∀ x, 0 ≤ x → g a * x ≤ f x) ∧
    (∀ x, 0 ≤ x → f x = f 0 + ∫ y in (0:ℝ)..x, D y) := by
  intro f D
  obtain ⟨_,hom,tri,mono⟩ := hg
  have hc : ConvexOn ℝ univ f := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ r s hr hs he
    have heq : z + (r*x + s*y) • a = r • (z + x • a) + s • (z + y • a) := by
      rw [smul_add,smul_add,smul_smul,smul_smul,add_add_add_comm,
        ← add_smul,he,one_smul,add_smul]
    simp only [f, smul_eq_mul, heq]
    refine (tri _ _).trans ?_
    rw [hom,hom,abs_of_nonneg hr,abs_of_nonneg hs]
  have hf : Continuous f := continuousOn_univ.mp (hc.continuousOn isOpen_univ)
  have hdiff (x : ℝ) : HasDerivWithinAt f (D x) (Ioi x) x := by
    simpa only [D,derivWithin_Ioi_eq_Ici] using
      hc.hasDerivWithinAt_rightDeriv_of_mem_interior (x := x) (by simp)
  have hsl (x y : ℝ) (hxy : x < y) : D x ≤ slope f x y :=
    hc.le_slope_of_hasDerivWithinAt_Ioi (mem_univ x) (mem_univ y) hxy (hdiff x)
  have hmono : Monotone D := by
    intro x y hxy
    simpa only [D,derivWithin_Ioi_eq_Ici] using
      hc.monotoneOn_rightDeriv (a := x) (b := y) (by simp) (by simp) hxy
  have hzero : f 0 = g z := by simp [f]
  refine ⟨hzero,?_,?_,hmono,right_cont f D hf hmono hdiff hsl,?_,?_⟩
  · apply ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp (hdiff 0))
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 ≤ t := (mem_Ioi.mp ht).le
    rw [slope_def_field,sub_zero,hzero]
    exact div_nonneg (sub_nonneg.mpr
      (mono z (z + t • a) hz (le_add_of_nonneg_right (smul_nonneg ht' ha)))) ht'
  · intro x _
    refine (hsl x (x+1) (by linarith)).trans ?_
    rw [slope_def_field,add_sub_cancel_left,div_one]
    have ht := tri (z + x • a) a
    simp only [f,add_smul,one_smul,← add_assoc]
    linarith only [ht]
  · intro x hx
    have ht := mono (x • a) (z + x • a) (smul_nonneg hx ha) (le_add_of_nonneg_left hz)
    rw [hom,abs_of_nonneg hx,mul_comm] at ht
    exact ht
  · intro x hx
    have hi := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx hf.continuousOn
      (fun y _ => hdiff y) hmono.intervalIntegrable
    rw [hi]
    ring

end Curv

open MeasureTheory

namespace Curv

theorem hinge (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ν (Set.Iic 0) = 0)
    (x : ℝ) (hx : 0 ≤ x) :
    (∫ y in (0:ℝ)..x, ν.real (Set.Iic y)) = ∫ t, max (x-t) 0 ∂ν := by
  let F (y t : ℝ) := (Set.Iic y).indicator (1 : ℝ → ℝ) t
  have hi : Integrable (Function.uncurry F) ((volume.restrict (Set.Ioc 0 x)).prod ν) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
      measurableSet_le measurable_snd measurable_fst
    exact (integrable_const (1:ℝ)).indicator hset
  have hpos : ∀ᵐ t ∂ν, 0 < t := by
    rw [ae_iff]
    simp only [not_lt]
    exact hν
  rw [intervalIntegral.integral_of_le hx]
  calc
    _ = ∫ y in Set.Ioc (0:ℝ) x, ∫ t, F y t ∂ν := by
      apply integral_congr_ae
      exact ae_of_all _ (fun y => (integral_indicator_one measurableSet_Iic).symm)
    _ = ∫ t, (∫ y in Set.Ioc (0:ℝ) x, F y t) ∂ν := integral_integral_swap (f := F) hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hpos] with t ht
      have he : Set.Ici t ∩ Set.Ioc 0 x = Set.Icc t x := by
        ext y
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ht.trans_le h.1, h.2⟩⟩
      change (∫ y in Set.Ioc (0:ℝ) x, (Set.Ici t).indicator (1 : ℝ → ℝ) y) = _
      rw [integral_indicator_one measurableSet_Ici, measureReal_restrict_apply measurableSet_Ici,
        he, Real.volume_real_Icc]

end Curv

namespace Curv
open Filter Set Topology

/-- The right derivative is held fixed to the left of zero.
This leaves no artificial atom at the origin. -/
theorem stmeasure (D : ℝ → ℝ) (c : ℝ)
    (dc : ∀ x, 0 ≤ x → D x ≤ c) (dm : Monotone D)
    (dr : ∀ x, ContinuousWithinAt D (Ici x) x) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ν (Iic 0) = 0 ∧
      ν.real univ ≤ c - D 0 ∧ ∀ y, 0 ≤ y → ν.real (Iic y) = D y - D 0 := by
  let F : StieltjesFunction ℝ :=
    { toFun := fun x => D (max x 0)
      mono' := fun _ _ h => dm (max_le_max h le_rfl)
      right_continuous' := fun x => by
        have h : ContinuousWithinAt (fun y : ℝ => max y 0) (Ici x) x := by fun_prop
        exact (dr (max x 0)).comp (f := fun t : ℝ => max t 0) h (fun _ hy => max_le_max (mem_Ici.mp hy) le_rfl) }
  have bot : Tendsto F atBot (𝓝 (D 0)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx
    change D 0 = D (max x 0)
    rw [max_eq_right hx.le]
  have val (y : ℝ) (hy : 0 ≤ y) :
      F.measure (Iic y) = ENNReal.ofReal (D y - D 0) := by
    rw [F.measure_Iic bot]
    change ENNReal.ofReal (D (max y 0) - D 0) = _
    rw [max_eq_left hy]
  have cap : F.measure univ ≤ ENNReal.ofReal (c - D 0) := by
    have eq : univ = ⋃ n : ℕ, Iic (n:ℝ) := by
      ext y
      simp only [mem_univ, mem_iUnion, mem_Iic, true_iff]
      exact exists_nat_ge y
    have inc : Monotone (fun n : ℕ => Iic (n:ℝ)) :=
      fun _ _ h => Iic_subset_Iic.mpr (by exact_mod_cast h)
    rw [eq, inc.measure_iUnion]
    refine iSup_le fun n => ?_
    rw [val (n:ℝ) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub (dc _ (by positivity)) le_rfl)
  have fin : IsFiniteMeasure F.measure := ⟨lt_of_le_of_lt cap ENNReal.ofReal_lt_top⟩
  refine ⟨F.measure, fin, by simp [val 0 le_rfl], ?_, ?_⟩
  · have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top cap
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (dc 0 le_rfl))] at h
    exact h
  · intro y hy
    rw [Measure.real, val y hy, ENNReal.toReal_ofReal (sub_nonneg.mpr (dm hy))]

/-- Monotone truncation recovers genuine integrability along with the bound. -/
theorem moment (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ν (Iic 0) = 0)
    (z : ℝ) (hz : 0 ≤ z)
    (bound : ∀ x : ℝ, 0 ≤ x → ν.real univ * x - (∫ t, max (x-t) 0 ∂ν) ≤ z) :
    Integrable (fun t : ℝ => t) ν ∧ ∫ t, t ∂ν ≤ z := by
  have pos : ∀ᵐ t ∂ν, 0 ≤ t := by
    rw [ae_iff]
    apply measure_mono_null _ hν
    intro t ht
    exact le_of_not_ge ht
  let f := fun (n : ℕ) (t : ℝ) => min t (n:ℝ)
  have tr (n : ℕ) :
      (∫⁻ t, ENNReal.ofReal (f n t) ∂ν) ≤ ENNReal.ofReal z := by
    have nh : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
    have integr : Integrable (fun t => max ((n:ℝ)-t) 0) ν := by
      refine Integrable.of_bound (by fun_prop) n ?_
      filter_upwards [pos] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (sub_le_self _ ht) nh
    have eq : f n = fun t => (n:ℝ) - max ((n:ℝ) - t) 0 := by
      funext t
      unfold f
      rcases le_total t (n:ℝ) with e|e
      · rw [min_eq_left e, max_eq_left (sub_nonneg.mpr e)]; ring
      · rw [min_eq_right e, max_eq_right (sub_nonpos.mpr e), sub_zero]
    have hi : Integrable (f n) ν := by
      rw [eq]
      exact (integrable_const _).sub integr
    have nn : 0 ≤ᵐ[ν] f n := pos.mono fun t ht => le_min ht nh
    rw [← ofReal_integral_eq_lintegral_ofReal hi nn]
    apply ENNReal.ofReal_le_ofReal
    rw [eq, integral_sub (integrable_const _) integr, integral_const, smul_eq_mul]
    exact bound _ nh
  have lim : (∫⁻ t, ENNReal.ofReal t ∂ν) ≤ ENNReal.ofReal z := by
    let F := fun (n : ℕ) t => ENNReal.ofReal (f n t)
    have meas (n : ℕ) : Measurable (F n) := by unfold F f; fun_prop
    have inc : Monotone F := by
      intro n m h t
      exact ENNReal.ofReal_le_ofReal (min_le_min le_rfl (by exact_mod_cast h))
    have eq : (fun t : ℝ => ENNReal.ofReal t) = fun t => ⨆ n, F n t := by
      funext t
      apply le_antisymm
      · obtain ⟨n,hn⟩ := exists_nat_ge t
        exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal (le_min le_rfl hn))
      · exact iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _)
    rw [show (∫⁻ t, ENNReal.ofReal t ∂ν) = ∫⁻ t, ⨆ n, F n t ∂ν from congrArg (lintegral ν) eq,
        lintegral_iSup meas inc]
    exact iSup_le tr
  have ai : AEStronglyMeasurable (fun t : ℝ => t) ν := measurable_id.aestronglyMeasurable
  refine ⟨⟨ai,(hasFiniteIntegral_iff_ofReal pos).2 (lim.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae pos ai]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top lim).trans_eq (ENNReal.toReal_ofReal hz)

theorem represent (f D : ℝ → ℝ) (c : ℝ)
    (d0 : 0 ≤ D 0) (dc : ∀ x, 0 ≤ x → D x ≤ c) (dm : Monotone D)
    (dr : ∀ x, ContinuousWithinAt D (Set.Ici x) x)
    (lo : ∀ x, 0 ≤ x → c * x ≤ f x)
    (ft : ∀ x, 0 ≤ x → f x = f 0 + ∫ y in (0:ℝ)..x, D y) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ν (Iic 0) = 0 ∧ ν univ ≤ ENNReal.ofReal c ∧
      Integrable (fun t : ℝ => t) ν ∧ ∫ t, t ∂ν ≤ f 0 ∧
      ∀ x : ℝ, 0 ≤ x → f x = f 0 + D 0 * x + ∫ t, max (x - t) 0 ∂ν := by
  obtain ⟨ν,hfin,hν,hc,he⟩ := stmeasure D c dc dm dr
  have mass : ν univ ≤ ENNReal.ofReal c := by
    have h := ENNReal.ofReal_le_ofReal (hc.trans (sub_le_self _ d0))
    rwa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
  have rep (x : ℝ) (hx : 0 ≤ x) : f x = f 0 + D 0 * x + ∫ t, max (x - t) 0 ∂ν := by
    have e : (∫ y in (0:ℝ)..x, ν.real (Iic y)) = ∫ y in (0:ℝ)..x, D y - D 0 := by
      refine intervalIntegral.integral_congr ?_
      intro y hy
      rw [uIcc_of_le hx] at hy
      exact he y hy.1
    rw [← hinge ν hν x hx, e,
      intervalIntegral.integral_sub dm.intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, ft x hx]
    ring
  have hz : 0 ≤ f 0 := by simpa using lo 0 le_rfl
  have mom := moment ν hν (f 0) hz (by
    intro x hx
    linarith only [lo x hx, rep x hx, mul_le_mul_of_nonneg_right hc hx])
  exact ⟨ν,hfin,hν,mass,mom.1,mom.2,rep⟩
end Curv

namespace LawLocalComp

open MeasureTheory

noncomputable def scaleCall (Y : Law) (r t : ℝ) :=
  ∑ y ∈ Y.w.support, Y.w y * max (r * y - t) 0

theorem gain (Y : Law) (θ t : ℝ) (ht : 0 ≤ θ) :
    call Y t + θ * upperMoment Y t ≤ scaleCall Y (1+θ) t := by
  unfold call upperMoment scaleCall
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y hy => ?_
  by_cases h : t < y
  · have hy0 : 0 ≤ y := Y.supp y hy
    have he : 0 ≤ (1+θ) * y - t := by nlinarith [mul_nonneg ht hy0]
    rw [if_pos h, max_eq_left (sub_nonneg.mpr h.le), max_eq_left he]
    exact le_of_eq (by ring)
  · rw [if_neg h, max_eq_right (sub_nonpos.mpr (not_lt.mp h)), mul_zero, mul_zero, zero_add]
    exact mul_nonneg (Y.nonneg y) (le_max_right _ _)

theorem avg_call (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ν (Set.Iic 0) = 0)
    (f : ℝ → ℝ) (u v : ℝ)
    (rep : ∀ x, 0 ≤ x → f x = u + v * x + ∫ t, max (x-t) 0 ∂ν)
    (Y : Law) (r : ℝ) (hr : 0 ≤ r) :
    Integrable (scaleCall Y r) ν ∧
    (∑ y ∈ Y.w.support, Y.w y * f (r*y)) =
      u + v*(r*mean Y) + ∫ t, scaleCall Y r t ∂ν := by
  have htp : ∀ᵐ t ∂ν, 0 < t := by
    rw [ae_iff]
    simpa [Set.Iic] using hν
  have hi (y : ℝ) (hy : y ∈ Y.w.support) :
      Integrable (fun t => Y.w y * max (r*y - t) 0) ν := by
    apply Integrable.const_mul
    have hxy : 0 ≤ r * y := mul_nonneg hr (Y.supp y hy)
    refine (integrable_const (μ := ν) (r*y)).mono' (by fun_prop) ?_
    filter_upwards [htp] with t ht
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ ht.le) hxy
  refine ⟨integrable_finsetSum _ hi,?_⟩
  unfold scaleCall mean
  rw [integral_finsetSum _ hi]
  calc
    _ = ∑ y ∈ Y.w.support, (u * Y.w y + v * r * (y * Y.w y) +
        ∫ t, Y.w y * max (r*y - t) 0 ∂ν) := by
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [rep _ (mul_nonneg hr (Y.supp y hy)), integral_const_mul]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum,Y.sum_one]
      ring

end LawLocalComp

namespace LawLocalComp

private theorem cm_fiber_sum (X : Law) (π : ℝ × ℝ →₀ ℝ) (g : ℝ × ℝ → ℝ)
    (h : ∀ x : ℝ, ∑ z ∈ π.support with g z = x, z.1 * π z = x * X.w x) :
    mean X = ∑ z ∈ π.support, z.1 * π z := by
  classical
  let S := X.w.support ∪ π.support.image g
  calc
    mean X = ∑ x ∈ S, x * X.w x := by
      unfold mean
      refine Finset.sum_subset (Finset.subset_union_left) ?_
      intro x _ hx
      have hz : X.w x = 0 := by simpa only [Finsupp.mem_support_iff, not_ne_iff] using hx
      rw [hz, mul_zero]
    _ = ∑ x ∈ S, ∑ z ∈ π.support with g z = x, z.1 * π z :=
      Finset.sum_congr rfl (fun x _ => (h x).symm)
    _ = _ := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro z hz
      have hg : g z ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem g hz)
      simp [hg]

theorem cm_mean (X Y : Law) (h : IsCondMean X Y) : mean X = mean Y := by
  obtain ⟨π, _, hX, _, hY⟩ := h
  refine Eq.trans (cm_fiber_sum X π Prod.fst ?_) (cm_fiber_sum Y π Prod.snd hY).symm
  intro x
  rw [← hX x, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro z hz
  rw [(Finset.mem_filter.mp hz).2]

end LawLocalComp

namespace LawLocalComp

noncomputable def Av {n : ℕ} (X : Fin n → Law) (f : (Fin n → ℝ) → ℝ) : ℝ :=
  ∑ x ∈ Fintype.piFinset (fun j => (X j).w.support), (∏ j, (X j).w (x j)) * f x

/-- Resample one coordinate of a product law by exchanging its old and fresh atoms. -/
theorem refresh {n : ℕ} (X : Fin n → Law) (i : Fin n) (Y : Law)
    (f : (Fin n → ℝ) → ℝ) :
    Av (Function.update X i Y) f =
      Av X (fun x => ∑ y ∈ Y.w.support, Y.w y * f (Function.update x i y)) := by
  classical
  let U := Function.update X i Y
  let S := Fintype.piFinset (fun j => (U j).w.support)
  let T := Fintype.piFinset (fun j => (X j).w.support)
  let sw := fun p : (Fin n → ℝ) × ℝ => (Function.update p.1 i p.2, p.1 i)
  let L := fun p : (Fin n → ℝ) × ℝ =>
    ((∏ j, (U j).w (p.1 j)) * f p.1) * (X i).w p.2
  let R := fun p : (Fin n → ℝ) × ℝ =>
    (∏ j, (X j).w (p.1 j)) * (Y.w p.2 * f (Function.update p.1 i p.2))
  have back (x : Fin n → ℝ) (y : ℝ) :
      Function.update (Function.update x i y) i (x i) = x := by
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [Function.update_of_ne hj]
  have inv (p) : sw (sw p) = p := by simp [sw,back]
  have left (x : Fin n → ℝ) :
      (∏ j, (U j).w (x j)) =
        Y.w (x i) * ∏ j ∈ Finset.univ.erase i, (X j).w (x j) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [U,Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have right (x : Fin n → ℝ) (y : ℝ) :
      (∏ j, (X j).w ((Function.update x i y) j)) =
        (X i).w y * ∏ j ∈ Finset.univ.erase i, (X j).w (x j) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  calc
    _ = ∑ p ∈ S ×ˢ (X i).w.support, L p := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [L]
      rw [← Finset.mul_sum, (X i).sum_one, mul_one]
    _ = ∑ p ∈ T ×ˢ Y.w.support, R p := by
      refine Finset.sum_bij' (fun p _ => sw p) (fun p _ => sw p) ?_ ?_
        (fun p _ => inv p) (fun p _ => inv p) ?_
      · rintro ⟨x,y⟩ h
        simp only [S,T,Finset.mem_product,Fintype.mem_piFinset,sw] at h ⊢
        refine ⟨fun j => ?_,by simpa [U] using h.1 i⟩
        by_cases hj : j = i
        · subst j; simpa using h.2
        · simpa [U,Function.update_of_ne hj] using h.1 j
      · rintro ⟨x,y⟩ h
        simp only [S,T,Finset.mem_product,Fintype.mem_piFinset,sw] at h ⊢
        refine ⟨fun j => ?_,h.1 i⟩
        by_cases hj : j = i
        · subst j; simpa [U] using h.2
        · simpa [U,Function.update_of_ne hj] using h.1 j
      · rintro ⟨x,y⟩ _
        dsimp only [L,R,sw]
        rw [left x, right x y, back]
        ring
    _ = _ := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [R]
      rw [Finset.mul_sum]

end LawLocalComp

open MeasureTheory
namespace LawLocalComp

theorem mean_nonneg (X : Law) : 0 ≤ mean X :=
  Finset.sum_nonneg fun t ht => mul_nonneg (X.supp t ht) (X.nonneg t)

/-- Law replacement against an arbitrary fixed nonnegative background.
No conditional-mean hypothesis beyond equality of the means is needed here. -/
theorem local_step {d : ℕ} (g : (Fin d → ℝ) → ℝ) (hg : IsMonotoneNorm g)
    (z a : Fin d → ℝ) (hz : 0 ≤ z) (ha : 0 ≤ a)
    (X Y : Law) (me : mean X = mean Y)
    (θ α β : ℝ) (hθ : 0 ≤ θ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (cert : ∀ t, 0 ≤ t → call X t - call Y t ≤ θ * upperMoment Y t + α * mean X + β * t) :
    (∑ x ∈ X.w.support, X.w x * g (z + x • a)) ≤
      (∑ y ∈ Y.w.support, Y.w y * g (z + ((1+θ)*y) • a)) +
        α * mean X * g a + β * g z := by
  let f := fun x : ℝ => g (z + x • a)
  let D := fun x : ℝ => derivWithin f (Set.Ici x) x
  obtain ⟨e0,h0,hc,hm,hr,hlo,hft⟩ := Curv.data g hg z a hz ha
  obtain ⟨ν,hfin,hν,hcap,hi,ht,hrep⟩ := Curv.represent f D (g a) h0 hc hm hr hlo hft
  change f 0 = g z at e0
  change 0 ≤ D 0 at h0
  obtain ⟨ix,ex⟩ := avg_call ν hν f (f 0) (D 0) hrep X 1 zero_le_one
  obtain ⟨iy,ey⟩ := avg_call ν hν f (f 0) (D 0) hrep Y (1+θ) (by positivity)
  have ix1 : scaleCall X 1 = call X := by
    funext t
    simp [scaleCall,call]
  rw [ix1] at ix
  rw [ix1] at ex
  simp only [one_mul] at ex
  have nn : ∀ᵐ t ∂ν, 0 ≤ t := by
    rw [ae_iff]
    apply measure_mono_null _ hν
    intro t hp
    exact le_of_not_ge hp
  have ic : Integrable (fun _ : ℝ => α * mean X) ν := integrable_const _
  have il : Integrable (fun t : ℝ => β * t) ν := hi.const_mul _
  have es : (∫ t, call X t ∂ν) - (∫ t, scaleCall Y (1+θ) t ∂ν) ≤
      ν.real Set.univ * (α * mean X) + β * ∫ t, t ∂ν := by
    have est : (∫ t, call X t - scaleCall Y (1+θ) t ∂ν) ≤
        ∫ t, α * mean X + β * t ∂ν := by
      apply integral_mono_ae (ix.sub iy) (ic.add il)
      filter_upwards [nn] with t ht
      change call X t - scaleCall Y (1+θ) t ≤ α * mean X + β * t
      linarith only [cert t ht, gain Y θ t hθ]
    rw [integral_sub ix iy, integral_add ic il, integral_const, smul_eq_mul, integral_const_mul] at est
    exact est
  have cap : ν.real Set.univ ≤ g a := by
    have cg := h0.trans (hc 0 le_rfl)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcap).trans_eq (ENNReal.toReal_ofReal cg)
  have costs := mul_le_mul_of_nonneg_right cap (mul_nonneg hα (mean_nonneg X))
  have zm := mul_le_mul_of_nonneg_left ht hβ
  have dm := mul_nonneg (mul_nonneg h0 hθ) (mean_nonneg X)
  rw [← me] at ey
  change (∑ x ∈ X.w.support, X.w x * f x) ≤
    (∑ y ∈ Y.w.support, Y.w y * f ((1+θ)*y)) + α * mean X * g a + β * g z
  rw [ex,ey,← e0]
  linarith only [es,costs,zm,dm]

theorem reverse_step {d : ℕ} (g : (Fin d → ℝ) → ℝ) (hg : IsMonotoneNorm g)
    (z a : Fin d → ℝ) (hz : 0 ≤ z) (ha : 0 ≤ a)
    (X Y : Law) (me : mean X = mean Y) (cert : ∀ t, 0 ≤ t → 0 ≤ call X t - call Y t) :
    (∑ y ∈ Y.w.support, Y.w y * g (z + y • a)) ≤
      ∑ x ∈ X.w.support, X.w x * g (z + x • a) := by
  have h := local_step g hg z a hz ha Y X me.symm 0 0 0 le_rfl le_rfl le_rfl
    (fun t ht => by simpa using sub_nonpos.mpr (sub_nonneg.mp (cert t ht)))
  simpa using h

end LawLocalComp

namespace LawLocalComp

variable {n d : ℕ}

def mixLaw (X Y : Fin n → Law) (s : Finset (Fin n)) (j : Fin n) : Law :=
  if j ∈ s then Y j else X j

noncomputable def V (X Y : Fin n → Law) (a : Fin n → Fin d → ℝ) (g : (Fin d → ℝ) → ℝ)
    (θ : ℝ) (s : Finset (Fin n)) :=
  Av (mixLaw X Y s) fun x => g (∑ j, (((if j ∈ s then 1+θ else 1) : ℝ) * x j) • a j)

noncomputable def otherSum (a : Fin n → Fin d → ℝ) (θ : ℝ) (s : Finset (Fin n))
    (i : Fin n) (x : Fin n → ℝ) :=
  ∑ j ∈ Finset.univ.erase i, (((if j ∈ s then 1+θ else 1) : ℝ) * x j) • a j

theorem refresh_split (X Y : Fin n → Law) (a : Fin n → Fin d → ℝ)
    (g : (Fin d → ℝ) → ℝ) (θ : ℝ) (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s) :
    V X Y a g θ s = Av (mixLaw X Y s) (fun x =>
      ∑ y ∈ (X i).w.support, (X i).w y * g (otherSum a θ s i x + y • a i)) ∧
    V X Y a g θ (insert i s) = Av (mixLaw X Y s) (fun x =>
      ∑ y ∈ (Y i).w.support, (Y i).w y * g (otherSum a θ s i x + ((1+θ)*y) • a i)) := by
  classical
  have he : Function.update (mixLaw X Y s) i (X i) = mixLaw X Y s := by
    rw [show X i = mixLaw X Y s i by simp [mixLaw,hi], Function.update_eq_self]
  have he' : Function.update (mixLaw X Y s) i (Y i) = mixLaw X Y (insert i s) := by
    funext j
    by_cases e : j = i
    · subst j
      simp [mixLaw]
    · simp [mixLaw,e]
  let f := fun (s : Finset (Fin n)) (x : Fin n → ℝ) =>
    g (∑ j, (((if j ∈ s then 1+θ else 1) : ℝ) * x j) • a j)
  have pre := refresh (mixLaw X Y s) i (X i) (f s)
  have post := refresh (mixLaw X Y s) i (Y i) (f (insert i s))
  rw [he] at pre
  rw [he'] at post
  constructor
  · refine pre.trans (congrArg (Av (mixLaw X Y s)) ?_)
    funext x
    refine Finset.sum_congr rfl fun y _ => congrArg (fun z => (X i).w y * g z) ?_
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [if_neg hi,one_mul,Function.update_self]
    refine congrArg (fun z => z + y • a i) (Finset.sum_congr rfl ?_)
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  · refine post.trans (congrArg (Av (mixLaw X Y s)) ?_)
    funext x
    refine Finset.sum_congr rfl fun y _ => congrArg (fun z => (Y i).w y * g z) ?_
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [Finset.mem_insert_self,if_true,Function.update_self]
    refine congrArg (fun z => z + ((1+θ)*y) • a i) (Finset.sum_congr rfl ?_)
    intro j hj
    have h := (Finset.mem_erase.mp hj).1
    simp only [Function.update_of_ne h, Finset.mem_insert, h, false_or]

theorem other_bounds (a : Fin n → Fin d → ℝ) (ha : ∀ j, 0 ≤ a j)
    (θ : ℝ) (hθ : 0 ≤ θ) (s : Finset (Fin n)) (i : Fin n)
    (x : Fin n → ℝ) (hx : 0 ≤ x) :
    0 ≤ otherSum a θ s i x ∧ otherSum a θ s i x ≤ (1+θ) • ∑ j, x j • a j := by
  have xn (j : Fin n) : 0 ≤ x j := hx j
  constructor
  · exact Finset.sum_nonneg fun j _ =>
      smul_nonneg (mul_nonneg (by split <;> positivity) (xn j)) (ha j)
  · rw [Finset.smul_sum]
    refine le_trans (b := ∑ j ∈ Finset.univ.erase i, (1+θ) • x j • a j) ?_ ?_
    · refine Finset.sum_le_sum fun j _ => ?_
      rw [smul_smul]
      exact smul_le_smul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by split <;> linarith) (xn j)) (ha j)
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ =>
        smul_nonneg (by positivity) (smul_nonneg (xn j) (ha j))
end LawLocalComp

namespace LawLocalComp

variable {n : ℕ} (X : Fin n → Law)

theorem av_const (c : ℝ) : Av X (fun _ => c) = c := by
  unfold Av
  rw [← Finset.sum_mul, ← Finset.prod_univ_sum (fun j => (X j).w.support) (fun j y => (X j).w y)]
  simp [(fun j => (X j).sum_one)]

theorem av_add (f g : (Fin n → ℝ) → ℝ) :
    Av X (fun x => f x + g x) = Av X f + Av X g := by
  simp only [Av, mul_add, Finset.sum_add_distrib]

theorem av_smul (c : ℝ) (f : (Fin n → ℝ) → ℝ) :
    Av X (fun x => c * f x) = c * Av X f := by
  unfold Av
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _

theorem av_mono (f g : (Fin n → ℝ) → ℝ)
    (le : ∀ x, 0 ≤ x → f x ≤ g x) : Av X f ≤ Av X g := by
  unfold Av
  refine Finset.sum_le_sum fun x hx => ?_
  have h : 0 ≤ x := fun j => (X j).supp (x j) (Fintype.mem_piFinset.mp hx j)
  exact mul_le_mul_of_nonneg_left (le x h) (Finset.prod_nonneg fun j _ => (X j).nonneg _)

end LawLocalComp

namespace LawLocalComp

theorem mean_jensen {n d : ℕ} (g : (Fin d → ℝ) → ℝ) (hg : IsMonotoneNorm g)
    (X : Fin n → Law) (a : Fin n → Fin d → ℝ) :
    g (∑ j, mean (X j) • a j) ≤ expNorm g X a := by
  classical
  let W (x : Fin n → ℝ) := ∏ j, (X j).w (x j)
  let L (x : Fin n → ℝ) := ∑ j, x j • a j
  let S := Fintype.piFinset (fun j => (X j).w.support)
  have hm (i : Fin n) : (∑ x ∈ S, W x * x i) = mean (X i) := by
    have h := refresh X i (X i) (fun x => x i)
    simp only [Function.update_eq_self, Function.update_self] at h
    rw [av_const] at h
    exact h.trans (Finset.sum_congr rfl fun y _ => mul_comm _ _)
  have hv : (∑ j, mean (X j) • a j) = ∑ x ∈ S, W x • L x := by
    simp_rw [← hm, Finset.sum_smul, L, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  have hsum (s : Finset (Fin n → ℝ)) :
      g (∑ x ∈ s, W x • L x) ≤ ∑ x ∈ s, W x * g (L x) := by
    induction s using Finset.induction_on with
    | empty =>
      have h0 : g 0 = 0 := by simpa using hg.2.1 0 0
      simp [h0]
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      have hw : 0 ≤ W x := Finset.prod_nonneg fun j _ => (X j).nonneg _
      apply le_trans (hg.2.2.1 _ _)
      rw [hg.2.1, abs_of_nonneg hw]
      exact add_le_add le_rfl ih
  rw [hv]
  exact hsum S

end LawLocalComp

namespace LawLocalComp
variable {d n : ℕ}

theorem v_zero (X Y : Fin n → Law) (a : Fin n → Fin d → ℝ) (g : (Fin d → ℝ) → ℝ)
    (θ : ℝ) : V X Y a g θ ∅ = expNorm g X a := by
  have he : mixLaw X Y ∅ = X := by funext j; simp [mixLaw]
  simp [V,he,Av,expNorm]

theorem v_last (X Y : Fin n → Law) (a : Fin n → Fin d → ℝ) (g : (Fin d → ℝ) → ℝ)
    (hg : IsMonotoneNorm g) (θ : ℝ) (hθ : 0 ≤ θ) :
    V X Y a g θ Finset.univ = (1+θ) * expNorm g Y a := by
  have he : mixLaw X Y Finset.univ = Y := by funext j; simp [mixLaw]
  unfold V
  rw [he]
  have hs (x : Fin n → ℝ) :
      g (∑ j, (((if j ∈ (Finset.univ : Finset (Fin n)) then 1+θ else 1) : ℝ) * x j) • a j) =
        (1+θ) * g (∑ j, x j • a j) := by
    simp only [Finset.mem_univ, if_true, mul_smul, ← Finset.smul_sum, hg.2.1, abs_of_nonneg (show 0 ≤ 1+θ by positivity)]
  simp_rw [hs]
  exact av_smul Y (1+θ) (fun x => g (∑ j, x j • a j))

theorem advance (X Y : Fin n → Law) (θ α β : ℝ) (hθ : 0 ≤ θ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hCM : ∀ j, IsCondMean (X j) (Y j))
    (hcert : ∀ j, ∀ t : ℝ, 0 ≤ t → 0 ≤ call (X j) t - call (Y j) t ∧
      call (X j) t - call (Y j) t ≤ θ * upperMoment (Y j) t + α * mean (X j) + β * t)
    (a : Fin n → Fin d → ℝ) (ha : ∀ j, 0 ≤ a j)
    (g : (Fin d → ℝ) → ℝ) (hg : IsMonotoneNorm g)
    (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s) :
    V X Y a g 0 (insert i s) ≤ V X Y a g 0 s ∧
    V X Y a g θ s ≤ V X Y a g θ (insert i s) +
      α * mean (X i) * g (a i) + β * ((1+θ)*V X Y a g 0 s) := by
  have me := cm_mean (X i) (Y i) (hCM i)
  constructor
  · obtain ⟨pre,post⟩ := refresh_split X Y a g 0 s i hi
    rw [post,pre]
    apply av_mono
    intro x hx
    simpa only [add_zero,one_mul] using reverse_step g hg _ (a i)
      (other_bounds a ha 0 le_rfl s i x hx).1 (ha i) (X i) (Y i) me
      (fun t ht => (hcert i t ht).1)
  · obtain ⟨pre,post⟩ := refresh_split X Y a g θ s i hi
    rw [pre,post]
    let A := mixLaw X Y s
    let H := fun x : Fin n → ℝ => g (otherSum a θ s i x)
    let K := fun x : Fin n → ℝ => g (∑ j, x j • a j)
    let B := fun x : Fin n → ℝ =>
      ∑ y ∈ (Y i).w.support, (Y i).w y * g (otherSum a θ s i x + ((1+θ)*y) • a i)
    have hv : V X Y a g 0 s = Av A K := by simp [V,A,K]
    have bg : Av A H ≤ (1+θ)*V X Y a g 0 s := by
      rw [hv, ← av_smul]
      apply av_mono
      intro x hx
      obtain ⟨hz,le⟩ := other_bounds a ha θ hθ s i x hx
      have z := hg.2.2.2 _ _ hz le
      rw [hg.2.1,abs_of_nonneg (show 0 ≤ 1+θ by positivity)] at z
      exact z
    refine le_trans (b := Av A (fun x => B x + α * mean (X i) * g (a i) + β * H x)) ?_ ?_
    · apply av_mono
      intro x hx
      exact local_step g hg _ (a i) (other_bounds a ha θ hθ s i x hx).1 (ha i)
        (X i) (Y i) me θ α β hθ hα hβ (fun t ht => (hcert i t ht).2)
    · rw [av_add,av_add,av_const,av_smul]
      exact add_le_add_right (mul_le_mul_of_nonneg_left bg hβ) _

end LawLocalComp

open LawLocalComp

theorem solution {d n : ℕ} (X Y : Fin n → Law) (θ α β : ℝ) (hθ : 0 ≤ θ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hCM : ∀ j, IsCondMean (X j) (Y j))
    (hcert : ∀ j, ∀ t : ℝ, 0 ≤ t → 0 ≤ call (X j) t - call (Y j) t ∧
      call (X j) t - call (Y j) t ≤ θ * upperMoment (Y j) t + α * mean (X j) + β * t)
    (a : Fin n → Fin d → ℝ) (ha : ∀ j, 0 ≤ a j) (q : ℕ) (hq : dirRank a ≤ q)
    (g : (Fin d → ℝ) → ℝ) (hg : IsMonotoneNorm g) :
    (1 - α * q - β * n * (1 + θ)) * expNorm g X a ≤ (1 + θ) * expNorm g Y a ∧
      expNorm g Y a ≤ expNorm g X a := by
  let F := expNorm g X a
  have est (s : Finset (Fin n)) : V X Y a g 0 s ≤ F ∧
      F ≤ V X Y a g θ s + α * (∑ j ∈ s, mean (X j) * g (a j)) +
        s.card * (β * ((1+θ)*F)) := by
    induction s using Finset.induction_on with
    | empty => simp [v_zero,F]
    | @insert i s hi ih =>
      obtain ⟨low,up⟩ := advance X Y θ α β hθ hα hβ hCM hcert a ha g hg s i hi
      refine ⟨low.trans ih.1,?_⟩
      have adj := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih.1
        (show 0 ≤ 1+θ by positivity)) hβ
      rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      linarith only [up,adj,ih.2]
  obtain ⟨rev,fw⟩ := est Finset.univ
  rw [v_last X Y a g hg 0 le_rfl,add_zero,one_mul] at rev
  rw [v_last X Y a g hg θ hθ,Finset.card_univ,Fintype.card_fin] at fw
  have rk := rank_bound g hg n q a (fun i => mean (X i)) ha (fun _ => mean_nonneg _) hq
  have cost := rk.trans (mul_le_mul_of_nonneg_left (mean_jensen g hg X a) (Nat.cast_nonneg q))
  change (1-α*q-β*n*(1+θ))*F ≤ (1+θ)*expNorm g Y a ∧ expNorm g Y a ≤ F
  change (∑ j, mean (X j) * g (a j)) ≤ (q:ℝ) * F at cost
  refine ⟨?_,rev⟩
  linarith only [fw,mul_le_mul_of_nonneg_left cost hα]
