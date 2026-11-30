-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.geometricLevyGridSignedCharacteristicRootsV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:02:42.161668+00:00
-- url     : https://prove2.me/submissions/4c508c59-9a60-45f0-8a6e-7962c1a9a96c

import Theorems.hex_09.hex_66.Thm_Kyprianou_Ch06_Bridges_mixedGeneratingFourierRootIsCharacteristicV2
import Mathlib
import Theorems.hex_c3.hex_57.Thm_Kyprianou_Ch06_finiteReversalExtremumIndices
import Theorems.hex_4c.hex_68.Thm_Kyprianou_Ch06_finiteWalkMaximumSelectorEvents
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Function.Floor
import Theorems.hex_4c.hex_2a.Thm_Kyprianou_Ch06_geometricTimeRandomWalkSignedFactorsWithTies
import Theorems.hex_01.hex_a5.Thm_Kyprianou_Ch06_Bridges_gridLevyIncrementsAndClockIndependenceV2
import Theorems.hex_be.hex_3c.Thm_Kyprianou_Ch06_Bridges_exponentialStrictGridGeometricV2
import Mathlib.Probability.Independence.Basic
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Exact signed epoch-height independence and reversal for a positive mesh
of a general Lévy process, stopped strictly before an independent exponential
clock. Last maximum and first minimum are the complementary tie convention. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (e : Omega → NNReal) (he : Measurable e)
    (p : Real) (hp : 0 < p) (d : NNReal) (hd : 0 < d)
    (hExp : ∀ t : NNReal, P {w | t < e w} =
      ENNReal.ofReal (Real.exp (-p * (t : Real))))
    (hind : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i}) :
    let S := fun n : Nat => X ((n : NNReal)*d)
    let Gamma := fun w => Nat.ceil ((e w : Real)/(d : Real))-1
    let high := fun w => sSup ((fun n : Nat => S n w) '' {n | n ≤ Gamma w})
    let low := fun w => sInf ((fun n : Nat => S n w) '' {n | n ≤ Gamma w})
    let G := fun w => sSup {n : Nat | n ≤ Gamma w ∧ S n w = high w}
    let D := fun w => sInf {n : Nat | n ≤ Gamma w ∧ S n w = low w}
    let pos := fun w => ((G w : NNReal)*d, S (G w) w)
    let neg := fun w => (((Gamma w-G w : Nat) : NNReal)*d,
      S (Gamma w) w-S (G w) w)
    let mu := P.map pos
    let nu := P.map neg
    (∀ᵐ z ∂mu, 0 ≤ z.2) ∧ (∀ᵐ z ∂nu, z.2 ≤ 0) ∧
    Measurable pos ∧ Measurable neg ∧
    (∀ m : Nat, 0 < m →
      ∃ r : Measure (NNReal × Real), IsProbabilityMeasure r ∧
        ∀ v t : Real,
          (∫ z, Complex.exp (Complex.I*(↑(v*(z.1 : Real)+t*z.2) : Complex)) ∂mu) =
          (∫ z, Complex.exp (Complex.I*(↑(v*(z.1 : Real)+t*z.2) : Complex)) ∂r)^m) ∧
    (∀ m : Nat, 0 < m →
      ∃ r : Measure (NNReal × Real), IsProbabilityMeasure r ∧
        ∀ v t : Real,
          (∫ z, Complex.exp (Complex.I*(↑(v*(z.1 : Real)+t*z.2) : Complex)) ∂nu) =
          (∫ z, Complex.exp (Complex.I*(↑(v*(z.1 : Real)+t*z.2) : Complex)) ∂r)^m) := by
  dsimp only
  let S := fun n : Nat => X ((n : NNReal)*d)
  let H (t : NNReal) := Nat.ceil ((t : Real)/(d : Real))-1
  let Gamma := H ∘ e
  let q := Real.exp (-p * (d : Real))
  have hdR : 0 < (d : Real) := by exact_mod_cast hd
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos hp hdR])
  have hparam : 0 < 1-q ∧ 1-q < 1 := by constructor <;> linarith
  have hH : Measurable H :=
    (measurable_of_countable (fun n : Nat => n-1)).comp
      (Nat.measurable_ceil.comp ((measurable_id : Measurable (fun t : NNReal => t)).coe_nnreal_real.div_const (d : Real)))
  obtain ⟨hGamma,hGeo⟩ := Bridges.exponentialStrictGridGeometricV2 P e he p hp d hd hExp
  obtain ⟨hInc,hInd⟩ := Bridges.gridLevyIncrementsAndClockIndependenceV2
    P X hX e he H hH d hd hind
  have hGeo' (n : Nat) : P {w | Gamma w = n} =
      ENNReal.ofReal ((1-q)*(1-(1-q))^n) := by
    have h : 1-(1-q) = q := by ring
    rw [h]
    exact hGeo n
  have hzero : ∀ᵐ w ∂P, S 0 w = 0 := by
    simpa [S] using hX.2.1
  have h := geometricTimeRandomWalkSignedFactorsWithTies P S Gamma (1-q)
    hparam (fun n => hX.1 _) hGamma hzero hInc hGeo' hInd
  rcases h with ⟨hh,hl,hG,hD,hGf,hDf,hN,_,_,_,_,_,_,_,_,hI,hR,_,_,hposroot,hnegroot⟩
  let high := fun w => sSup ((fun n : Nat => S n w) '' {n | n ≤ Gamma w})
  let low := fun w => sInf ((fun n : Nat => S n w) '' {n | n ≤ Gamma w})
  let G := fun w => sSup {n : Nat | n ≤ Gamma w ∧ S n w = high w}
  let D := fun w => sInf {n : Nat | n ≤ Gamma w ∧ S n w = low w}
  have hmS (n : Nat) : Measurable (S n) := hX.1 _
  have heval (a : Omega → Nat) (ha : Measurable a) :
      Measurable (fun w => S (a w) w) := by
    intro A hA
    have hset : {w | S (a w) w ∈ A} =
        ⋃ n : Nat, {w | a w = n} ∩ {w | S n w ∈ A} := by
      ext w
      simp only [mem_ofPred_eq,mem_iUnion,mem_inter_iff]
      exact ⟨fun hw => ⟨a w,rfl,hw⟩,fun ⟨n,hn,hw⟩ => hn ▸ hw⟩
    change MeasurableSet {w | S (a w) w ∈ A}
    rw [hset]
    exact MeasurableSet.iUnion fun n =>
      (measurableSet_eq_fun ha measurable_const).inter (hmS n hA)
  let U := fun w => (G w,S (G w) w)
  let V := fun w => (Gamma w-G w,S (Gamma w) w-S (G w) w)
  let W := fun w => (D w,S (D w) w)
  have hU : Measurable U := hG.prodMk (heval G hG)
  have hV : Measurable V := (hGamma.sub hG).prodMk ((heval Gamma hGamma).sub (heval G hG))
  have hW : Measurable W := hDf.prodMk (heval D hDf)
  let scale (z : Nat × Real) : NNReal × Real := ((z.1 : NNReal)*d,z.2)
  have hscale : Measurable scale :=
    ((measurable_of_countable (fun n : Nat => (n : NNReal)*d)).comp
      measurable_fst).prodMk measurable_snd
  have hpos : Measurable (scale ∘ U) := hscale.comp hU
  have hneg : Measurable (scale ∘ V) := hscale.comp hV
  have hGle (w : Omega) : G w ≤ Gamma w :=
    (finiteReversalExtremumIndices (fun n => S n w) (Gamma w)).2.1
  have hcriterion (w : Omega) :
      (∀ j : Nat, j < G w → S j w ≤ S (G w) w) ∧
      (∀ j : Nat, 0 < j → j ≤ Gamma w-G w →
        S (G w+j) w-S (G w) w < 0) := by
    have h := (finiteWalkMaximumSelectorEvents (fun j => S j w) (G w) (Gamma w-G w)).2
    have he : G w+(Gamma w-G w) = Gamma w := Nat.add_sub_of_le (hGle w)
    simp only [he] at h
    exact h.mp rfl
  refine ⟨?_,?_,hpos,hneg,?_,?_⟩
  · apply (ae_map_iff hpos.aemeasurable (measurableSet_le measurable_const measurable_snd)).mpr
    filter_upwards [hzero] with w hw
    change 0 ≤ S (G w) w
    by_cases hg : G w = 0
    · rw [hg,hw]
    · rw [← hw]
      exact (hcriterion w).1 0 (Nat.pos_of_ne_zero hg)
  · apply (ae_map_iff hneg.aemeasurable (measurableSet_le measurable_snd measurable_const)).mpr
    filter_upwards [] with w
    change S (Gamma w) w - S (G w) w ≤ 0
    by_cases hg : Gamma w-G w = 0
    · have he : Gamma w = G w := le_antisymm (Nat.sub_eq_zero_iff_le.mp hg) (hGle w)
      simp [he]
    · have h := (hcriterion w).2 (Gamma w-G w) (Nat.pos_of_ne_zero hg) le_rfl
      rw [Nat.add_sub_of_le (hGle w)] at h
      exact h.le
  · intro m hm
    obtain ⟨r,hr,hroot⟩ := hposroot m hm
    letI : IsProbabilityMeasure r := hr
    letI : IsProbabilityMeasure (P.map U) := Measure.isProbabilityMeasure_map hU.aemeasurable
    have hroot' (s t : Real) (hs : 0 < s) (hs1 : s < 1) :
        (∫ z, (s : Complex)^z.1*Complex.exp (Complex.I*(↑(t*z.2) : Complex)) ∂P.map U) =
        (∫ z, (s : Complex)^z.1*Complex.exp (Complex.I*(↑(t*z.2) : Complex)) ∂r)^m := by
      have hf : Measurable (fun z : Nat × Real => (s : Complex)^z.1*Complex.exp (Complex.I*(↑(t*z.2) : Complex))) :=
        ((measurable_of_countable (fun n : Nat => (s : Complex)^n)).comp measurable_fst).mul (by fun_prop)
      rw [integral_map hU.aemeasurable hf.aestronglyMeasurable]
      simpa [U,Complex.ofReal_pow] using hroot s t hs hs1.le
    refine ⟨r.map scale,Measure.isProbabilityMeasure_map hscale.aemeasurable,?_⟩
    intro v t
    let f (z : NNReal × Real) := Complex.exp (Complex.I*(↑(v*(z.1 : Real)+t*z.2) : Complex))
    have hf : Measurable f := by dsimp [f]; fun_prop
    have hh := Bridges.mixedGeneratingFourierRootIsCharacteristicV2 (P.map U) r m hroot' (d : Real) v t
    change (∫ z, f z ∂P.map (scale ∘ U)) = (∫ z, f z ∂r.map scale)^m
    rw [← Measure.map_map hscale hU,integral_map hscale.aemeasurable hf.aestronglyMeasurable,
      integral_map hscale.aemeasurable hf.aestronglyMeasurable]
    have he : (fun z : Nat × Real => f (scale z)) =
        fun z => Complex.exp (Complex.I*(↑(v*(z.1 : Real)*(d : Real)+t*z.2) : Complex)) := by
      funext z
      dsimp [f,scale]
      push_cast
      congr 2 <;> ring
    simpa only [Function.comp_def,he] using hh
  · intro m hm
    obtain ⟨r,hr,hroot⟩ := hnegroot m hm
    letI : IsProbabilityMeasure r := hr
    letI : IsProbabilityMeasure (P.map W) := Measure.isProbabilityMeasure_map hW.aemeasurable
    have hroot' (s t : Real) (hs : 0 < s) (hs1 : s < 1) :
        (∫ z, (s : Complex)^z.1*Complex.exp (Complex.I*(↑(t*z.2) : Complex)) ∂P.map W) =
        (∫ z, (s : Complex)^z.1*Complex.exp (Complex.I*(↑(t*z.2) : Complex)) ∂r)^m := by
      have hf : Measurable (fun z : Nat × Real => (s : Complex)^z.1*Complex.exp (Complex.I*(↑(t*z.2) : Complex))) :=
        ((measurable_of_countable (fun n : Nat => (s : Complex)^n)).comp measurable_fst).mul (by fun_prop)
      rw [integral_map hW.aemeasurable hf.aestronglyMeasurable]
      simpa [W,Complex.ofReal_pow] using hroot s t hs hs1.le
    refine ⟨r.map scale,Measure.isProbabilityMeasure_map hscale.aemeasurable,?_⟩
    intro v t
    let f (z : NNReal × Real) := Complex.exp (Complex.I*(↑(v*(z.1 : Real)+t*z.2) : Complex))
    have hf : Measurable f := by dsimp [f]; fun_prop
    have hh := Bridges.mixedGeneratingFourierRootIsCharacteristicV2 (P.map W) r m hroot' (d : Real) v t
    change (∫ z, f z ∂P.map (scale ∘ V)) = (∫ z, f z ∂r.map scale)^m
    rw [← Measure.map_map hscale hV,show P.map V = P.map W from hR,
      integral_map hscale.aemeasurable hf.aestronglyMeasurable,
      integral_map hscale.aemeasurable hf.aestronglyMeasurable]
    have he : (fun z : Nat × Real => f (scale z)) =
        fun z => Complex.exp (Complex.I*(↑(v*(z.1 : Real)*(d : Real)+t*z.2) : Complex)) := by
      funext z
      dsimp [f,scale]
      push_cast
      congr 2 <;> ring
    simpa only [Function.comp_def,he] using hh
