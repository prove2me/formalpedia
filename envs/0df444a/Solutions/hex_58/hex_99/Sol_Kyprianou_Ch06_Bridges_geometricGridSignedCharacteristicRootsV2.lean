-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.geometricGridSignedCharacteristicRootsV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:06:49.664226+00:00
-- url     : https://prove2.me/submissions/6a8aa8fd-5965-4fc4-8bb1-7edba4360a88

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
    let rev := fun w => ((D w : NNReal)*d, S (D w) w)
    Measurable pos ∧ Measurable rev ∧
      (∀ m : Nat, 0 < m → ∃ nu : ProbabilityMeasure (NNReal × Real), ∀ v t : Real,
        (∫ w, Complex.exp (Complex.I*(↑(v*(pos w).1.val+t*(pos w).2) : Complex)) ∂P) =
        (∫ z, Complex.exp (Complex.I*(↑(v*z.1.val+t*z.2) : Complex)) ∂(nu : Measure (NNReal × Real)))^m) ∧
      (∀ m : Nat, 0 < m → ∃ nu : ProbabilityMeasure (NNReal × Real), ∀ v t : Real,
        (∫ w, Complex.exp (Complex.I*(↑(v*(rev w).1.val+t*(rev w).2) : Complex)) ∂P) =
        (∫ z, Complex.exp (Complex.I*(↑(v*z.1.val+t*z.2) : Complex)) ∂(nu : Measure (NNReal × Real)))^m) := by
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
  have transformRoot (Y : Omega → Nat × Real) (hY : Measurable Y)
      (hRoots : ∀ m : Nat, 0 < m → ∃ nu : Measure (Nat × Real), IsProbabilityMeasure nu ∧
        ∀ s theta : Real, 0 < s → s ≤ 1 →
          (∫ w, (↑(s^(Y w).1) : Complex)*Complex.exp (Complex.I*(↑(theta*(Y w).2) : Complex)) ∂P) =
          (∫ z, (↑(s^z.1) : Complex)*Complex.exp (Complex.I*(↑(theta*z.2) : Complex)) ∂nu)^m) :
      ∀ m : Nat, 0 < m → ∃ nu : ProbabilityMeasure (NNReal × Real), ∀ v t : Real,
        (∫ w, Complex.exp (Complex.I*(↑(v*(scale (Y w)).1.val+t*(scale (Y w)).2) : Complex)) ∂P) =
        (∫ z, Complex.exp (Complex.I*(↑(v*z.1.val+t*z.2) : Complex)) ∂(nu : Measure (NNReal × Real)))^m := by
    intro m hm
    obtain ⟨nu,hnu,hroot⟩ := hRoots m hm
    letI : IsProbabilityMeasure nu := hnu
    letI : IsProbabilityMeasure (P.map Y) := Measure.isProbabilityMeasure_map hY.aemeasurable
    have hroot' (s theta : Real) (hs : 0 < s) (hs1 : s < 1) :
        (∫ z, (s : Complex)^z.1*Complex.exp (Complex.I*(↑(theta*z.2) : Complex)) ∂P.map Y) =
        (∫ z, (s : Complex)^z.1*Complex.exp (Complex.I*(↑(theta*z.2) : Complex)) ∂nu)^m := by
      have hf : Measurable (fun z : Nat × Real => (s : Complex)^z.1*Complex.exp (Complex.I*(↑(theta*z.2) : Complex))) :=
        ((measurable_of_countable (fun n : Nat => (s : Complex)^n)).comp measurable_fst).mul (by fun_prop)
      rw [integral_map hY.aemeasurable hf.aestronglyMeasurable]
      simpa only [Complex.ofReal_pow] using hroot s theta hs hs1.le
    refine ⟨⟨nu.map scale, Measure.isProbabilityMeasure_map hscale.aemeasurable⟩,?_⟩
    intro v t
    let f (z : NNReal × Real) := Complex.exp (Complex.I*(↑(v*z.1.val+t*z.2) : Complex))
    have hf : Measurable f := by dsimp [f]; fun_prop
    have hcomp : Measurable (f ∘ scale) := hf.comp hscale
    change (∫ w, f (scale (Y w)) ∂P) = (∫ z, f z ∂nu.map scale)^m
    rw [integral_map hscale.aemeasurable hf.aestronglyMeasurable]
    have hh := Bridges.mixedGeneratingFourierRootIsCharacteristicV2 (P.map Y) nu m hroot' (d : Real) v t
    have he : (fun z : Nat × Real => Complex.exp (Complex.I*(↑(v*(z.1 : Real)*(d : Real)+t*z.2) : Complex))) = f ∘ scale := by
      funext z
      dsimp [f,scale]
      push_cast
      congr 2
      ring
    rw [he,integral_map hY.aemeasurable hcomp.aestronglyMeasurable] at hh
    exact hh
  exact ⟨hscale.comp hU,hscale.comp hW, transformRoot U hU hposroot, transformRoot W hW hnegroot⟩
