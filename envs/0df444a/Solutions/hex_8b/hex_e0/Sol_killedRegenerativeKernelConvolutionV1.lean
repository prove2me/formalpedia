-- Prove2me | solution 1 for killedRegenerativeKernelConvolutionV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T14:19:52.983937+00:00
-- url     : https://prove2.me/submissions/19dd5251-34fa-4d5e-94ed-97589377b369

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Data.NNReal.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (G : NNReal → MeasurableSpace Omega)
    (Z : NNReal → Omega → NNReal × NNReal) (R : NNReal → Set Omega)
    (hG : ∀ r, G r ≤ m)
    (hZ : ∀ r, @Measurable Omega (NNReal × NNReal) (G r) inferInstance (Z r))
    (hR : ∀ r, MeasurableSet[G r] (R r))
    (hAdd : ∀ s t, ∀ᵐ w ∂P, w ∈ R (s+t) →
      Z s w + (Z (s+t) w - Z s w) = Z (s+t) w)
    (hReg : ∀ s t, ∀ D : Set Omega, MeasurableSet[G s] D →
      ∀ B : Set (NNReal × NNReal), MeasurableSet B →
      P (D ∩ R (s+t) ∩ {w | Z (s+t) w-Z s w ∈ B}) =
        P (D ∩ R s) * P (R t ∩ Z t ⁻¹' B)) :
    let K (r : NNReal) := Measure.map (Z r) (P.restrict (R r))
    (∀ r, K r univ ≤ 1) ∧
    ∀ s t, K (s+t) =
      Measure.map (fun p : (NNReal × NNReal) × (NNReal × NNReal) => p.1 + p.2)
        ((K s).prod (K t)) := by
  dsimp only
  let K (r : NNReal) := Measure.map (Z r) (P.restrict (R r))
  have hZm (r : NNReal) : Measurable (Z r) := (hZ r).mono (hG r) le_rfl
  have hRm (r : NNReal) : MeasurableSet (R r) := hG r _ (hR r)
  have hKu (r : NNReal) : K r univ = P (R r) := by
    rw [show K r = Measure.map (Z r) (P.restrict (R r)) from rfl,
      Measure.map_apply (hZm r) MeasurableSet.univ,Set.preimage_univ,Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter]
  have hK (r : NNReal) : IsFiniteMeasure (K r) := ⟨by
    rw [hKu]
    exact measure_lt_top P _⟩
  constructor
  · intro r
    change K r univ ≤ 1
    rw [hKu]
    exact prob_le_one
  · intro s t
    change K (s+t) = Measure.map _ ((K s).prod (K t))
    let V (w : Omega) := Z (s+t) w - Z s w
    have hV : Measurable V :=
      ((hZm (s+t)).fst.sub (hZm s).fst).prodMk ((hZm (s+t)).snd.sub (hZm s).snd)
    have hPair : Measurable (fun w => (Z s w,V w)) := (hZm s).prodMk hV
    have hJoint : Measure.map (fun w => (Z s w,V w)) (P.restrict (R (s+t))) = (K s).prod (K t) := by
      symm
      apply Measure.prod_eq
      intro A B hA hB
      let D := Z s ⁻¹' A
      have hD : MeasurableSet[G s] D := hZ s hA
      have hDm : MeasurableSet D := hZm s hA
      have hBm : MeasurableSet (V ⁻¹' B) := hV hB
      have hreg := hReg s t D hD B hB
      have he : (fun w => (Z s w,V w)) ⁻¹' (A ×ˢ B) ∩ R (s+t) =
          D ∩ R (s+t) ∩ {w | Z (s+t) w-Z s w ∈ B} := by
        ext w; simp only [D,V,mem_preimage,mem_inter_iff,mem_prod,mem_setOf_eq]; tauto
      rw [Measure.map_apply hPair (hA.prod hB),Measure.restrict_apply (hPair (hA.prod hB)),he,hreg]
      change P (D ∩ R s) * P (R t ∩ Z t ⁻¹' B) = _
      change _ = (Measure.map (Z s) (P.restrict (R s))) A *
         (Measure.map (Z t) (P.restrict (R t))) B
      rw [Measure.map_apply (hZm s) hA,Measure.map_apply (hZm t) hB,
        Measure.restrict_apply hDm,Measure.restrict_apply (hZm t hB),inter_comm (R t)]
    let add : (NNReal × NNReal) × (NNReal × NNReal) → NNReal × NNReal := fun p => p.1 + p.2
    have hAm : Measurable add :=
      (measurable_fst.fst.add measurable_snd.fst).prodMk
        (measurable_fst.snd.add measurable_snd.snd)
    change K (s+t) = Measure.map add ((K s).prod (K t))
    rw [← hJoint,Measure.map_map hAm hPair]
    unfold K
    symm
    apply Measure.map_congr
    change ∀ᵐ w ∂(P.restrict (R (s+t))), Z s w + (Z (s+t) w - Z s w) = Z (s+t) w
    rw [ae_restrict_iff' (hRm (s+t))]
    exact hAdd s t
