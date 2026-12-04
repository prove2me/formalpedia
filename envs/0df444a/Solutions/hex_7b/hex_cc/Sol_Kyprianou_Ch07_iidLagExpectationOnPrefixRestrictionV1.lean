-- Prove2me | solution 1 for Kyprianou.Ch07.iidLagExpectationOnPrefixRestrictionV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T20:03:09.202452+00:00
-- url     : https://prove2.me/submissions/5e448213-99fa-4ba9-89da-e8e75ada641c

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution (M : Measure ℝ) [IsProbabilityMeasure M]
    (k m : ℕ) (A : Set (Fin k → ℝ)) (hA : MeasurableSet A) (y : ℝ)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    let P := Measure.infinitePi (fun _ : ℕ => M)
    let I (w : ℕ → ℝ) (i : Fin k) := w i
    let Z (w : ℕ → ℝ) := y+∑ i ∈ Finset.range k, w i
    (∫⁻ w in I ⁻¹' A, f (y+∑ i ∈ Finset.range (k+m), w i) ∂P) =
      ∫⁻ z : ℝ, (∫⁻ v : Fin m → ℝ, f (z+∑ i,v i) ∂(Measure.pi fun _ => M))
        ∂(Measure.map Z (P.restrict (I ⁻¹' A))) := by
  have infiniteIidPrefixAndLagProductLawV1 (M : Measure ℝ) [IsProbabilityMeasure M] (k m : ℕ) :
      let P := Measure.infinitePi (fun _ : ℕ => M)
      let I (w : ℕ → ℝ) (i : Fin k) := w i
      let J (w : ℕ → ℝ) (j : Fin m) := w (k+j)
      P.map (fun w => (I w,J w)) =
        (Measure.pi (fun _ : Fin k => M)).prod (Measure.pi (fun _ : Fin m => M)) := by
    let P := Measure.infinitePi (fun _ : ℕ => M)
    let I (w : ℕ → ℝ) (i : Fin k) := w i
    let J (w : ℕ → ℝ) (j : Fin m) := w (k+j)
    have hI : Measurable I := measurable_pi_iff.mpr fun i => measurable_pi_apply (i:ℕ)
    have hJ : Measurable J := measurable_pi_iff.mpr fun j => measurable_pi_apply (k+j)
    let A := Finset.range k
    let B := Finset.Ico k (k+m)
    have hBA : Disjoint A B := Finset.disjoint_left.mpr (by
      intro n hn hm
      exact (Nat.not_lt_of_ge (Finset.mem_Ico.mp hm).1) (Finset.mem_range.mp hn))
    have hIndep : iIndepFun (fun n (w : ℕ → ℝ) => w n) P :=
      iIndepFun_infinitePi (X := fun _ z => z) (fun _ => measurable_id)
    have hIJ := iIndepFun.indepFun_finset A B hBA hIndep (fun n => measurable_pi_apply n)
    let f (w : ↥A → ℝ) (i : Fin k) := w ⟨i,Finset.mem_range.mpr i.isLt⟩
    let g (w : ↥B → ℝ) (j : Fin m) :=
      w ⟨k+j,Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _,Nat.add_lt_add_left j.isLt _⟩⟩
    have hfm : Measurable f := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
    have hgm : Measurable g := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
    have hInd : IndepFun I J P := hIJ.comp hfm hgm
    have hIm : P.map I = Measure.pi (fun _ : Fin k => M) := by
      rw [Measure.map_infinitePi_infinitePi_of_inj (f := fun i : Fin k => (i:ℕ)) Fin.val_injective,
        Measure.infinitePi_eq_pi]
    have hJm : P.map J = Measure.pi (fun _ : Fin m => M) := by
      have hinj : Function.Injective (fun j : Fin m => k+(j:ℕ)) :=
        fun i j h => Fin.val_injective (Nat.add_left_cancel h)
      rw [Measure.map_infinitePi_infinitePi_of_inj (f := fun j : Fin m => k+(j:ℕ)) hinj,
        Measure.infinitePi_eq_pi]
    have h := hInd.map_prod_eq_prod_map_map hI.aemeasurable hJ.aemeasurable
    rw [hIm,hJm] at h
    exact h

  have infiniteIidPrefixAndLagLIntegralV1 (M : Measure ℝ) [IsProbabilityMeasure M]
      (k m : ℕ) (F : (Fin k → ℝ) → (Fin m → ℝ) → ℝ≥0∞)
      (hF : Measurable (Function.uncurry F)) :
      (∫⁻ w : ℕ → ℝ, F (fun i : Fin k => w i) (fun j : Fin m => w (k+j))
        ∂(Measure.infinitePi fun _ => M)) =
        ∫⁻ x, ∫⁻ y, F x y ∂(Measure.pi fun _ => M) ∂(Measure.pi fun _ => M) := by
    let P := Measure.infinitePi (fun _ : ℕ => M)
    let I (w : ℕ → ℝ) (i : Fin k) := w i
    let J (w : ℕ → ℝ) (j : Fin m) := w (k+j)
    have hI : Measurable I := measurable_pi_iff.mpr fun i => measurable_pi_apply (i:ℕ)
    have hJ : Measurable J := measurable_pi_iff.mpr fun j => measurable_pi_apply (k+j)
    change (∫⁻ w, Function.uncurry F ((fun w => (I w,J w)) w) ∂P) = _
    rw [← lintegral_map hF (hI.prodMk hJ),infiniteIidPrefixAndLagProductLawV1 M k m]
    exact lintegral_prod _ hF.aemeasurable

  classical
  let P := Measure.infinitePi (fun _ : ℕ => M)
  let I (w : ℕ → ℝ) (i : Fin k) := w i
  let J (w : ℕ → ℝ) (j : Fin m) := w (k+j)
  let X (z : Fin k → ℝ) := y+∑ i,z i
  let Z (w : ℕ → ℝ) := y+∑ i ∈ Finset.range k,w i
  let G (z : ℝ) := ∫⁻ v : Fin m → ℝ, f (z+∑ i,v i) ∂(Measure.pi fun _ => M)
  have hI : Measurable I := measurable_pi_iff.mpr fun i => measurable_pi_apply (i:ℕ)
  have hJ : Measurable J := measurable_pi_iff.mpr fun j => measurable_pi_apply (k+j)
  have hX : Measurable X := by dsimp only [X]; fun_prop
  have hZ : Measurable Z := by dsimp only [Z]; fun_prop
  have hXI (w : ℕ → ℝ) : X (I w) = Z w := by simp [X,I,Z,Fin.sum_univ_eq_sum_range]
  have hZm (w : ℕ → ℝ) :
      y+(∑ i ∈ Finset.range (k+m), w i) = X (I w) + ∑ i, J w i := by
    rw [hXI,Finset.sum_range_add]
    have hLag : (∑ i : Fin m, J w i) = ∑ i ∈ Finset.range m, w (k+i) :=
      Fin.sum_univ_eq_sum_range (fun i : ℕ => w (k+i)) m
    rw [hLag]; simp only [Z,add_assoc]
  let F (z : Fin k → ℝ) (v : Fin m → ℝ) := if z ∈ A then f (X z+∑ i,v i) else 0
  have hm : Measurable (Function.uncurry F) := by
    dsimp only [Function.uncurry,F]
    apply Measurable.ite (hA.preimage measurable_fst) _ measurable_const
    exact hf.comp ((hX.comp measurable_fst).add (Finset.measurable_sum _ fun i _ =>
      (measurable_pi_apply i).comp measurable_snd))
  have hG : Measurable G := by
    have hh : Measurable (fun p : ℝ × (Fin m → ℝ) => f (p.1+∑ i, p.2 i)) :=
      hf.comp (measurable_fst.add (Finset.measurable_sum _ fun i _ =>
        (measurable_pi_apply i).comp measurable_snd))
    exact hh.lintegral_prod_right'
  have hF (z : Fin k → ℝ) : (∫⁻ v, F z v ∂(Measure.pi fun _ => M)) = A.indicator (G ∘ X) z := by
    by_cases hz : z ∈ A
    · simp [F,hz, G, Function.comp_def]
    · simp [F,hz]
  have hRestrict : (P.restrict (I ⁻¹' A)).map I =
      (Measure.pi (fun _ : Fin k => M)).restrict A := by
    have hIm : P.map I = Measure.pi (fun _ : Fin k => M) := by
      rw [Measure.map_infinitePi_infinitePi_of_inj (f := fun i : Fin k => (i:ℕ)) Fin.val_injective,
        Measure.infinitePi_eq_pi]
    rw [← hIm]
    ext U hU
    rw [Measure.map_apply hI hU,Measure.restrict_apply (hU.preimage hI),Measure.restrict_apply hU,
      Measure.map_apply hI (hU.inter hA),Set.preimage_inter]
  have hL :
      (∫⁻ w, F (I w) (J w) ∂P) =
        ∫⁻ z, ∫⁻ v, F z v ∂(Measure.pi fun _ => M) ∂(Measure.pi fun _ => M) :=
    infiniteIidPrefixAndLagLIntegralV1 M k m F hm
  have hP :
      (∫⁻ w, F (I w) (J w) ∂P) = ∫⁻ w in I ⁻¹' A, f (y+∑ i ∈ Finset.range (k+m), w i) ∂P := by
    rw [← lintegral_indicator (hA.preimage hI)]
    apply lintegral_congr
    intro w
    by_cases hw : I w ∈ A <;> simp [F,hw,hZm w]
  rw [hP] at hL
  change (∫⁻ w in I ⁻¹' A, f (y+∑ i ∈ Finset.range (k+m), w i) ∂P) =
    ∫⁻ z, G z ∂(Measure.map Z (P.restrict (I ⁻¹' A)))
  rw [hL,lintegral_map hG hZ]
  simp_rw [hF]
  rw [lintegral_indicator hA,← hRestrict,lintegral_map (hG.comp hX) hI]
  exact lintegral_congr fun w => congrArg G (hXI w)

