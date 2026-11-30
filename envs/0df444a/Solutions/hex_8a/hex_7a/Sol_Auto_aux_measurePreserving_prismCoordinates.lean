-- Prove2me | solution 1 for Auto.aux_measurePreserving_prismCoordinates
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:23:52.156843+00:00
-- url     : https://prove2.me/submissions/4913c1e5-8357-48a5-9abf-93ee7859bfdc

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_b0.hex_eb.Thm_Auto_aux_continuous_coordinateSum
public import Theorems.hex_76.hex_45.Thm_Auto_aux_measurePreserving_cubeDifference_symm
public import Theorems.hex_fe.hex_82.Thm_Auto_aux_concatVectorEquiv_apply
public import Theorems.hex_2f.hex_b5.Thm_Auto_aux_measurePreserving_concatVector
public import Theorems.hex_ee.hex_e2.Thm_Auto_aux_measurePreserving_prismTailScalarTranslation
public import Theorems.hex_f7.hex_b0.Thm_Auto_aux_prismCoordinateReorderEquiv_apply
public import Theorems.hex_b4.hex_01.Thm_Auto_aux_measurePreserving_prismCoordinateReorder
public import Theorems.hex_70.hex_18.Thm_Auto_aux_prismTailSplitEquiv_apply
public import Theorems.hex_0a.hex_30.Thm_Auto_aux_measurePreserving_prismTailSplit
public import Theorems.hex_b3.hex_15.Thm_Auto_aux_prismCoordinates_apply

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ) (hkn : k ≤ n) :
    MeasurePreserving (aux_prismCoordinates n k hkn) volume volume := by
  let e := aux_concatVectorEquiv n k hkn
  let A : RealVector k × (ℝ × RealVector n) →
      RealVector k × (ℝ × (RealVector k × RealVector (n - k))) := fun w =>
    (w.1, (w.2.1, e.symm w.2.2))
  have he : MeasurePreserving e volume volume := by
    simpa [e] using aux_measurePreserving_concatVector n k hkn
  have hesymm : MeasurePreserving e.symm volume volume := he.symm e
  have hA : MeasurePreserving A volume volume := by
    change MeasurePreserving
      (Prod.map (id : RealVector k → RealVector k)
        (Prod.map (id : ℝ → ℝ) e.symm)) volume volume
    simpa only [Measure.volume_eq_prod] using
      (MeasurePreserving.id (volume : Measure (RealVector k))).prod
        ((MeasurePreserving.id (volume : Measure ℝ)).prod hesymm)
  have hR : MeasurePreserving (aux_prismCoordinateReorderEquiv k (n - k)) volume volume :=
    aux_measurePreserving_prismCoordinateReorder k (n - k)
  let B : (RealVector k × RealVector k) × (ℝ × RealVector (n - k)) →
      (RealVector k × RealVector k) × (ℝ × RealVector (n - k)) := fun p =>
    ((p.1.1, p.1.1 + p.1.2),
      (p.2.1 - coordinateSum p.1.1 - coordinateSum p.2.2, p.2.2))
  have hbase : MeasurePreserving
      (fun a : RealVector k × RealVector k => (a.1, a.1 + a.2)) volume volume := by
    simpa only [Measure.volume_eq_prod] using aux_measurePreserving_cubeDifference_symm k
  have hBcont : Continuous (fun p : (RealVector k × RealVector k) ×
      (ℝ × RealVector (n - k)) =>
      (p.2.1 - coordinateSum p.1.1 - coordinateSum p.2.2, p.2.2)) := by
    have hq : Continuous (fun p : (RealVector k × RealVector k) ×
        (ℝ × RealVector (n - k)) => p.2.1) :=
      continuous_fst.comp continuous_snd
    have ha : Continuous (fun p : (RealVector k × RealVector k) ×
        (ℝ × RealVector (n - k)) => coordinateSum p.1.1) :=
      (aux_continuous_coordinateSum k).comp (continuous_fst.comp continuous_fst)
    have ht : Continuous (fun p : (RealVector k × RealVector k) ×
        (ℝ × RealVector (n - k)) => coordinateSum p.2.2) :=
      (aux_continuous_coordinateSum (n - k)).comp (continuous_snd.comp continuous_snd)
    exact ((hq.sub ha).sub ht).prodMk (continuous_snd.comp continuous_snd)
  have hBprod : MeasurePreserving B
      ((volume : Measure (RealVector k × RealVector k)).prod
        (volume : Measure (ℝ × RealVector (n - k))))
      ((volume : Measure (RealVector k × RealVector k)).prod
        (volume : Measure (ℝ × RealVector (n - k)))) := by
    have h := MeasurePreserving.skew_product
      (μa := (volume : Measure (RealVector k × RealVector k)))
      (μb := (volume : Measure (RealVector k × RealVector k)))
      (μc := (volume : Measure (ℝ × RealVector (n - k))))
      (μd := (volume : Measure (ℝ × RealVector (n - k))))
      (g := fun a q =>
        (q.1 - coordinateSum a.1 - coordinateSum q.2, q.2))
      hbase hBcont.measurable
      (ae_of_all _ fun a =>
        (aux_measurePreserving_prismTailScalarTranslation k (n - k) a.1).map_eq)
    simpa only [B, id_eq] using h
  have hB : MeasurePreserving B volume volume := by
    simpa only [Measure.volume_eq_prod] using hBprod
  let e₀ := aux_prismTailSplitEquiv (n - k) (0 : Fin (n - k + 1))
  have he₀ : MeasurePreserving e₀ volume volume := by
    simpa [e₀] using aux_measurePreserving_prismTailSplit (n - k) (0 : Fin (n - k + 1))
  have he₀symm : MeasurePreserving e₀.symm volume volume := he₀.symm e₀
  let C : (RealVector k × RealVector k) × (ℝ × RealVector (n - k)) →
      (RealVector k × RealVector k) × RealVector (n - k + 1) := fun p =>
    (p.1, e₀.symm p.2)
  have hC : MeasurePreserving C volume volume := by
    change MeasurePreserving
      (Prod.map (id : RealVector k × RealVector k → RealVector k × RealVector k) e₀.symm)
      volume volume
    simpa only [Measure.volume_eq_prod] using
      (MeasurePreserving.id (volume : Measure (RealVector k × RealVector k))).prod he₀symm
  have hcomp : MeasurePreserving
      (C ∘ B ∘ aux_prismCoordinateReorderEquiv k (n - k) ∘ A) volume volume :=
    hC.comp (hB.comp (hR.comp hA))
  have htail (s : ℝ) (a : RealVector k) (t : RealVector (n - k)) :
      e₀.symm (s - coordinateSum a - coordinateSum t, t) = aux_prismFiber s a t := by
    apply e₀.injective
    rw [MeasurableEquiv.apply_symm_apply, aux_prismTailSplitEquiv_apply]
    apply Prod.ext
    · rfl
    · funext j
      simp [aux_prismFiber, eraseVector]
  convert hcomp using 1
  funext w
  rcases w with ⟨u, s, z⟩
  obtain ⟨p, rfl⟩ := e.surjective z
  rcases p with ⟨a, t⟩
  have hcoords : aux_prismCoordinates n k hkn (u, (s, e (a, t))) =
      ((a, a + u), aux_prismFiber s a t) := by
    change aux_prismCoordinates n k hkn
      (u, (s, (aux_concatVectorEquiv n k hkn) (a, t))) =
        ((a, a + u), aux_prismFiber s a t)
    rw [aux_concatVectorEquiv_apply]
    exact aux_prismCoordinates_apply n k hkn u a s t
  simp only [Function.comp_apply, A, e, MeasurableEquiv.symm_apply_apply,
    aux_prismCoordinateReorderEquiv_apply, B, C]
  rw [hcoords]
  exact Prod.ext (Prod.ext rfl rfl) (htail s a t).symm
end Auto
