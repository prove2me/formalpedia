-- Prove2me | solution 1 for Auto.aux_measurePreserving_singlyCancellativeLiftScalarShear
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:35:36.81047+00:00
-- url     : https://prove2.me/submissions/db1ad932-7e7d-4bbf-b19e-a7ba766142e8

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_c9.hex_29.Thm_Auto_aux_volume_preserving_prod_swap

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ) :
    MeasurePreserving (aux_singlyCancellativeLiftScalarShear k) volume volume := by
  have hassoc : MeasurePreserving
      (MeasurableEquiv.prodAssoc :
        (RealVector k × ℝ) × ℝ ≃ᵐ RealVector k × (ℝ × ℝ)) volume volume :=
    volume_preserving_prodAssoc
  have hswapProd : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (RealVector k))
        (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ)) volume volume := by
    change MeasurePreserving
      (Prod.map (id : RealVector k → RealVector k) (Prod.swap : ℝ × ℝ → ℝ × ℝ))
      volume volume
    simpa only [Measure.volume_eq_prod] using
      (MeasurePreserving.id (volume : Measure (RealVector k))).prod
        (aux_volume_preserving_prod_swap (volume : Measure ℝ) (volume : Measure ℝ))
  have hassocSymm : MeasurePreserving
      (MeasurableEquiv.prodAssoc.symm :
        RealVector k × (ℝ × ℝ) ≃ᵐ (RealVector k × ℝ) × ℝ) volume volume :=
    (volume_preserving_prodAssoc (α₁ := RealVector k) (β₁ := ℝ) (γ₁ := ℝ)).symm
  have hswapBt : MeasurePreserving
      (fun p : (RealVector k × ℝ) × ℝ => ((p.1.1, p.2), p.1.2)) volume volume := by
    convert hassocSymm.comp (hswapProd.comp hassoc) using 1
    rfl
  have hfiberAt (q : ℝ) : MeasurePreserving
      (fun p : (RealVector k × ℝ) × ℝ => ((p.1.1, p.1.2 + q), p.2 - q))
      volume volume := by
    have hprod : MeasurePreserving
        (Prod.map
          (Prod.map (id : RealVector k → RealVector k) (fun b : ℝ => b + q))
          (fun t : ℝ => t - q))
        ((volume : Measure (RealVector k × ℝ)).prod (volume : Measure ℝ))
        ((volume : Measure (RealVector k × ℝ)).prod (volume : Measure ℝ)) := by
      exact ((MeasurePreserving.id (volume : Measure (RealVector k))).prod
        (measurePreserving_add_right (volume : Measure ℝ) q)).prod
          (measurePreserving_sub_right (volume : Measure ℝ) q)
    convert hprod using 1 <;> rfl
  have hfiber : MeasurePreserving
      (fun p : ℝ × ((RealVector k × ℝ) × ℝ) =>
        (p.1, ((p.2.1.1, p.2.1.2 + p.1), p.2.2 - p.1))) volume volume := by
    have h := MeasurePreserving.skew_product
      (μa := (volume : Measure ℝ)) (μb := (volume : Measure ℝ))
      (μc := (volume : Measure ((RealVector k × ℝ) × ℝ)))
      (μd := (volume : Measure ((RealVector k × ℝ) × ℝ)))
      (f := id)
      (g := fun (q : ℝ) (p : (RealVector k × ℝ) × ℝ) =>
        ((p.1.1, p.1.2 + q), p.2 - q))
      (MeasurePreserving.id (volume : Measure ℝ))
      (((continuous_snd.fst.fst).prodMk
        (continuous_snd.fst.snd.add continuous_fst)).prodMk
          (continuous_snd.snd.sub continuous_fst)).measurable
      (ae_of_all _ fun q => (hfiberAt q).map_eq)
    simpa only [Measure.volume_eq_prod, id_eq] using h
  have hswapIn : MeasurePreserving
      (Prod.swap : ((RealVector k × ℝ) × ℝ) × ℝ →
        ℝ × ((RealVector k × ℝ) × ℝ)) volume volume := by
    simpa only [Measure.volume_eq_prod] using
      (aux_volume_preserving_prod_swap
        (volume : Measure ((RealVector k × ℝ) × ℝ)) (volume : Measure ℝ))
  have hswapOut : MeasurePreserving
      (Prod.swap : ℝ × ((RealVector k × ℝ) × ℝ) →
        ((RealVector k × ℝ) × ℝ) × ℝ) volume volume := by
    simpa only [Measure.volume_eq_prod] using
      (aux_volume_preserving_prod_swap (volume : Measure ℝ)
        (volume : Measure ((RealVector k × ℝ) × ℝ)))
  have hliftSwap : MeasurePreserving
      (Prod.map (fun p : (RealVector k × ℝ) × ℝ => ((p.1.1, p.2), p.1.2))
        (id : ℝ → ℝ)) volume volume := by
    simpa only [Measure.volume_eq_prod] using
      hswapBt.prod (MeasurePreserving.id (volume : Measure ℝ))
  convert hliftSwap.comp (hswapOut.comp (hfiber.comp hswapIn)) using 1
  funext p
  rcases p with ⟨⟨⟨a, b⟩, t⟩, q⟩
  rfl
end Auto
