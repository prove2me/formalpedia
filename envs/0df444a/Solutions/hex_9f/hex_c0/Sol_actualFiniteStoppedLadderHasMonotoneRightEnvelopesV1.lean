-- Prove2me | solution 1 for actualFiniteStoppedLadderHasMonotoneRightEnvelopesV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T00:07:14.274485+00:00
-- url     : https://prove2.me/submissions/86ff830f-4085-4280-ab24-22041dc275ba

import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity

open Set Filter MeasureTheory Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false

private theorem coeUntopDAtFiniteAux (d : NNReal) {z : WithTop NNReal}
    (hz : z ≠ ⊤) : (↑(z.untopD d : NNReal) : WithTop NNReal) = z := by
  obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp hz
  rw [← hv,WithTop.untopD_coe]


/-- The finite right inverse of an arbitrary clock is right-continuous
at each surviving label. Monotonicity is built into strict inversion,
and bracketing uses an actual clock value strictly above the label. -/
private theorem finiteActualInverseClockRightContinuousBeforeLifetimeV1
    {Ω : Type} (L : NNReal → Ω → NNReal) (w : Ω) (s t : NNReal)
    (hs : inverseLocalTime L s w = (t:WithTop NNReal)) :
    Tendsto (fun r : NNReal => (inverseLocalTime L r w).untopD 0)
      (𝓝[>] s) (𝓝 t) := by
  let T (r : NNReal) := inverseLocalTime L r w
  let D := sSup ((fun u : NNReal => (L u w:WithTop NNReal)) '' univ)
  have hM : Monotone T := (Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).1
  have hA : (s:WithTop NNReal) < D :=
    ((Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).2 s).mpr (by
      rw [hs]; exact ne_of_lt (WithTop.coe_lt_top t))
  have hc : Continuous (fun r : NNReal => (r:WithTop NNReal)) := WithTop.continuous_coe
  have hh : Tendsto (fun r : NNReal => (r:WithTop NNReal)) (𝓝[>] s)
      (𝓝 (s:WithTop NNReal)) := (hc.tendsto s).mono_left nhdsWithin_le_nhds
  have hAlive : ∀ᶠ r : NNReal in 𝓝[>] s, (r:WithTop NNReal) < D := hh (Iio_mem_nhds hA)
  apply tendsto_order.2
  refine ⟨?_,?_⟩
  · intro a hat
    filter_upwards [self_mem_nhdsWithin,hAlive] with r hr hR
    have hT := hM (show s < r from hr).le
    rw [show T s = (t:WithTop NNReal) from hs] at hT
    have hfin : T r ≠ ⊤ := ((Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).2 r).mp hR
    have hCo : (↑((T r).untopD 0 : NNReal):WithTop NNReal) = T r := coeUntopDAtFiniteAux _ hfin
    have hlow : t ≤ (T r).untopD 0 := WithTop.coe_le_coe.mp (by rwa [hCo])
    exact hat.trans_le hlow
  · intro a hta
    have hWitness : ∃ u : NNReal, u < a ∧ s < L u w := by
      by_contra! hn
      have hle : (a:WithTop NNReal) ≤ T s := by
        apply le_sInf
        rintro _ ⟨u,hu,rfl⟩
        exact WithTop.coe_le_coe.mpr (le_of_not_gt (fun h => hu.not_ge (hn u h)))
      rw [show T s = (t:WithTop NNReal) from hs,WithTop.coe_le_coe] at hle
      exact hta.not_ge hle
    obtain ⟨u,hua,hLu⟩ := hWitness
    have he : ∀ᶠ r : NNReal in 𝓝[>] s, r < L u w :=
      nhdsWithin_le_nhds (Iio_mem_nhds hLu)
    filter_upwards [he] with r hr
    have hle : T r ≤ (u:WithTop NNReal) := sInf_le ⟨u,hr,rfl⟩
    have hfin : T r ≠ ⊤ := ne_top_of_lt (hle.trans_lt (WithTop.coe_lt_top _))
    have hCo : (↑((T r).untopD 0 : NNReal):WithTop NNReal) = T r := coeUntopDAtFiniteAux _ hfin
    have hle' : (T r).untopD 0 ≤ u := WithTop.coe_le_coe.mp (by rwa [hCo])
    exact hle'.trans_lt hua

theorem solution
    {Ω : Type} (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal) (w : Ω)
    (hM : Monotone (fun t => runningMaximum X t w))
    (hRight : ∀ t : NNReal, ContinuousWithinAt (fun u => runningMaximum X u w) (Ici t) t) :
    let D := sSup ((fun t : NNReal => (L t w:WithTop NNReal)) '' univ)
    let p (s : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (s:WithTop NNReal) < D then
        (inverseLocalTime L s w,
         (runningMaximum X ((inverseLocalTime L s w).untopD 0) w).toNNReal) else (⊤,⊤)
    Monotone (fun s => (p s).1) ∧ Monotone (fun s => (p s).2) ∧
      (∀ s, (p s).1 = ⨅ r : NNReal, if s < r then (p r).1 else ⊤) ∧
      (∀ s, (p s).2 = ⨅ r : NNReal, if s < r then (p r).2 else ⊤) := by
  classical
  dsimp only
  let D := sSup ((fun t : NNReal => (L t w:WithTop NNReal)) '' univ)
  let T (s : NNReal) := inverseLocalTime L s w
  let M (t : NNReal) := runningMaximum X t w
  let p (s : NNReal) : WithTop NNReal × WithTop NNReal :=
    if (s:WithTop NNReal) < D then (T s,(M ((T s).untopD 0)).toNNReal) else (⊤,⊤)
  have hTm : Monotone T := (Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).1
  have hS (s : NNReal) : (s:WithTop NNReal) < D ↔ T s ≠ ⊤ :=
    (Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).2 s
  have h1 (s : NNReal) : (p s).1 = T s := by
    by_cases hs : (s:WithTop NNReal) < D
    · have hp : p s = (T s,((M ((T s).untopD 0)).toNNReal:WithTop NNReal)) := if_pos hs
      rw [hp]
    · have ht : T s = ⊤ := by
        by_contra! hn
        exact hs ((hS s).mpr hn)
      have hp : p s = (⊤,⊤) := if_neg hs
      rw [hp,ht]
  have h2 : Monotone (fun s => (p s).2) := by
    intro a b hab
    by_cases hb : (b:WithTop NNReal) < D
    · have ha := (WithTop.coe_le_coe.mpr hab).trans_lt hb
      have ht := hTm hab
      change T a ≤ T b at ht
      rw [← coeUntopDAtFiniteAux 0 ((hS a).mp ha),← coeUntopDAtFiniteAux 0 ((hS b).mp hb),
        WithTop.coe_le_coe] at ht
      simp only [p,if_pos ha,if_pos hb,WithTop.coe_le_coe]
      exact Real.toNNReal_le_toNNReal (hM ht)
    · have hp : p b = (⊤,⊤) := if_neg hb
      change (p a).2 ≤ (p b).2
      rw [hp]
      exact le_top
  have hR (s : NNReal) :
      Tendsto p (𝓝[>] s) (𝓝 (p s)) := by
    by_cases hs : (s:WithTop NNReal) < D
    · obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp ((hS s).mp hs)
      have hTime := finiteActualInverseClockRightContinuousBeforeLifetimeV1 L w s t ht.symm
      have hc : Continuous (fun r : NNReal => (r:WithTop NNReal)) := WithTop.continuous_coe
      have hct : Tendsto (fun r : NNReal => (r:WithTop NNReal)) (𝓝[>] s)
          (𝓝 (s:WithTop NNReal)) := (hc.tendsto s).mono_left nhdsWithin_le_nhds
      have hAlive : ∀ᶠ r : NNReal in 𝓝[>] s, (r:WithTop NNReal) < D :=
        hct (Iio_mem_nhds hs)
      have hLeft : ∀ᶠ r in 𝓝[>] s, t ≤ (T r).untopD 0 := by
        filter_upwards [self_mem_nhdsWithin,hAlive] with r hr hr'
        have hh := hTm (show s < r from hr).le
        change T s ≤ T r at hh
        rwa [← ht,← coeUntopDAtFiniteAux 0 ((hS r).mp hr'),WithTop.coe_le_coe] at hh
      have hRestrict : Tendsto (fun r => (T r).untopD 0) (𝓝[>] s) (𝓝[≥] t) :=
        tendsto_nhdsWithin_iff.mpr ⟨hTime,hLeft⟩
      have hP1 : Tendsto (fun r => (↑((T r).untopD 0:NNReal):WithTop NNReal))
          (𝓝[>] s) (𝓝 (t:WithTop NNReal)) :=
        WithTop.continuous_coe.continuousAt.tendsto.comp hTime
      have hP2 : Tendsto (fun r => ((M ((T r).untopD 0)).toNNReal:WithTop NNReal))
          (𝓝[>] s) (𝓝 ((M t).toNNReal:WithTop NNReal)) :=
        WithTop.continuous_coe.continuousAt.tendsto.comp
          (continuous_real_toNNReal.continuousAt.tendsto.comp ((hRight t).tendsto.comp hRestrict))
      have hVal : p s = ((t:WithTop NNReal),((M t).toNNReal:WithTop NNReal)) := by
        have hp : p s = (T s,((M ((T s).untopD 0)).toNNReal:WithTop NNReal)) := if_pos hs
        rw [hp,← ht,WithTop.untopD_coe]
      rw [hVal]
      exact (hP1.prodMk_nhds hP2).congr' (hAlive.mono fun r hr => by
        change ((↑((T r).untopD 0:NNReal):WithTop NNReal),
          ((M ((T r).untopD 0)).toNNReal:WithTop NNReal)) = p r
        have hp : p r = (T r,((M ((T r).untopD 0)).toNNReal:WithTop NNReal)) := if_pos hr
        rw [hp,coeUntopDAtFiniteAux 0 ((hS r).mp hr)])
    · apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hh := (not_lt.mp hs).trans (WithTop.coe_le_coe.mpr (show s < r from hr).le)
      change p s = p r
      have h1 : p s = (⊤,⊤) := if_neg hs
      have h2 : p r = (⊤,⊤) := if_neg (not_lt.mpr hh)
      rw [h1,h2]
  have hOrd (f : NNReal → WithTop NNReal) (hm : Monotone f)
      (hr : ∀ s, Tendsto f (𝓝[>] s) (𝓝 (f s))) (s : NNReal) :
      f s = ⨅ r : NNReal, if s < r then f r else ⊤ := by
    haveI : (𝓝[>] s).NeBot := nhdsGT_neBot s
    apply le_antisymm
    · apply le_iInf
      intro r
      by_cases hsr : s < r
      · simpa only [if_pos hsr] using hm hsr.le
      · simp [hsr]
    · apply ge_of_tendsto (hr s)
      filter_upwards [self_mem_nhdsWithin] with r hr
      simpa only [if_pos (show s < r from hr)] using
        iInf_le (fun a : NNReal => if s < a then f a else ⊤) r
  have hMono1 : Monotone (fun s => (p s).1) := by
    intro a b hab
    change (p a).1 ≤ (p b).1
    rw [h1,h1]
    exact hTm hab
  exact ⟨hMono1,h2,hOrd _ hMono1 (fun s => continuous_fst.continuousAt.tendsto.comp (hR s)),
    hOrd _ h2 (fun s => continuous_snd.continuousAt.tendsto.comp (hR s))⟩
