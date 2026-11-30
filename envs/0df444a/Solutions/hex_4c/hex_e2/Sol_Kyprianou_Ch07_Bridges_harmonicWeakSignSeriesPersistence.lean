-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.harmonicWeakSignSeriesPersistence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:43:48.011824+00:00
-- url     : https://prove2.me/submissions/a7d6334f-8a75-40cf-921a-135df52faac2

import Theorems.hex_3c.hex_fd.Thm_Kyprianou_Ch07_Bridges_discountedNonnegativeSeriesExponentialBounds
import Theorems.hex_e7.hex_93.Thm_Kyprianou_Ch07_Bridges_geometricWeakSignPersistenceBounds
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (hS : ∀ n, Measurable (S n))
    (hZero : ∀ᵐ w ∂P, S 0 w=0)
    (hRect : ∀ (k : Nat) (A : Fin k → Set Real), (∀ i, MeasurableSet (A i)) →
      P {w | ∀ i : Fin k, S (i.val+1) w-S i.val w∈A i} =
        ∏ i : Fin k, P {w | S 1 w∈A i}) :
    let F := ∑' n : Nat, ENNReal.ofReal (1/(n+1:Real))*P {w | 0≤S (n+1) w}
    let c := P {w | ∀ j : Nat, 0<j → S j w<0}
    (F<⊤ ↔ 0<c) ∧ (0<c → F ≤ ENNReal.ofReal (-Real.log c.toReal)) := by
  dsimp only
  let b (n : Nat) := (P {w | 0≤S (n+1) w}).toReal/(n+1:Real)
  have hb (n : Nat) : 0≤b n ∧ b n≤1 := by
    have hh : (P {w | 0≤S (n+1) w}).toReal≤1 := by
      have h : P {w | 0≤S (n+1) w} ≤ 1 := by
        calc
          _ ≤ P univ := measure_mono (subset_univ _)
          _ = 1 := measure_univ
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top h
    constructor
    · exact div_nonneg ENNReal.toReal_nonneg (by positivity)
    · dsimp [b]
      exact (div_le_iff₀ (by positivity)).2 (by linarith [Nat.cast_nonneg (α:=Real) n])
  have he (n : Nat) : ENNReal.ofReal (1/(n+1:Real))*P {w | 0≤S (n+1) w} =
      ENNReal.ofReal (b n) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal (measure_ne_top P {w | 0≤S (n+1) w})]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [b]
    ring
  simp_rw [he]
  let A (N : Nat) : Set Omega := {w | ∀ j : Nat, 0<j → j≤N → S j w<0}
  let C : Set Omega := {w | ∀ j : Nat, 0<j → S j w<0}
  have hA (N : Nat) : MeasurableSet (A N) := by
    rw [show A N = ⋂ j : Nat, if 0<j ∧ j≤N then {w | S j w<0} else univ by
      ext w; simp [A]]
    apply MeasurableSet.iInter
    intro j
    split_ifs
    · exact measurableSet_lt (hS j) measurable_const
    · exact MeasurableSet.univ
  have hAnti : Antitone A := by
    intro n m hnm w hw j hj hjn
    exact hw j hj (hjn.trans hnm)
  have hInter : (⋂ N : Nat, A N) = C := by
    ext w
    simp only [mem_iInter]
    constructor
    · intro h j hj
      exact h j j hj le_rfl
    · intro h N j hj _
      exact h j hj
  have hDisc := Kyprianou.Ch07.Bridges.discountedNonnegativeSeriesExponentialBounds b hb
  have hGeom (q : Real) (hq : 0<q) (hq1 : q<1) :
      ∃ r : ENNReal, r≤1 ∧
        r.toReal=Real.exp (-(∑' n : Nat, q^(n+1)*b n)) ∧
        P C≤r ∧ ∀ N : Nat, r≤P (A N)+ENNReal.ofReal (1-q^N) := by
    obtain ⟨r,hr,hE,hC,hN⟩ :=
      Kyprianou.Ch07.Bridges.geometricWeakSignPersistenceBounds P S hS hZero hRect q hq hq1
    refine ⟨r,hr,?_,hC,hN⟩
    rw [hE]
    congr 2
    apply tsum_congr
    intro n
    dsimp [b]
    ring
  have hBack : 0<P C → (∑' n, ENNReal.ofReal (b n)) ≤
      ENNReal.ofReal (-Real.log (P C).toReal) := by
    intro hc
    apply hDisc.2 (P C).toReal (ENNReal.toReal_pos hc.ne' (measure_ne_top _ _))
    intro q hq hq1
    obtain ⟨r,hr,hE,hCr,_⟩ := hGeom q hq hq1
    rw [← hE]
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top hr) hCr
  refine ⟨⟨?_,fun hc => (hBack hc).trans_lt ENNReal.ofReal_lt_top⟩,hBack⟩
  intro hFin
  obtain ⟨c,hc,hBound⟩ := hDisc.1 hFin
  have hAN (N : Nat) : ENNReal.ofReal c ≤ P (A N) := by
    apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2
    let f (q : Real) := (P (A N)).toReal + (1-q^N)
    have hcont : Continuous f := by fun_prop
    have hlim : Tendsto f (𝓝[<] (1:Real)) (𝓝 (P (A N)).toReal) := by
      have hl : Tendsto f (𝓝[<] (1:Real)) (𝓝 (f 1)) :=
        (hcont.continuousAt (x:=(1:Real))).tendsto.mono_left nhdsWithin_le_nhds
      simpa [f] using hl
    have : NeBot (𝓝[<] (1:Real)) := nhdsWithin_Iio_neBot le_rfl
    apply ge_of_tendsto hlim
    filter_upwards [(eventually_gt_nhds (show (0:Real)<1 by norm_num)).filter_mono
      nhdsWithin_le_nhds,self_mem_nhdsWithin] with q hq hq1
    obtain ⟨r,hr,hE,_,hN⟩ := hGeom q hq hq1
    have hfin : P (A N)+ENNReal.ofReal (1-q^N) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,ENNReal.ofReal_ne_top⟩
    have hle := ENNReal.toReal_mono hfin (hN N)
    rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (pow_le_one₀ hq.le hq1.le))] at hle
    exact (hBound q hq hq1).trans (hE ▸ hle)
  have hl := tendsto_measure_iInter_atTop (μ:=P) (fun n => (hA n).nullMeasurableSet)
    hAnti ⟨0,measure_ne_top _ _⟩
  rw [hInter] at hl
  exact (ENNReal.ofReal_pos.mpr hc).trans_le (ge_of_tendsto' hl hAN)
