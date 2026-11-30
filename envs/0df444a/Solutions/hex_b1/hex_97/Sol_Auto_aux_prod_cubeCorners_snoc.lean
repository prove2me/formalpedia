-- Prove2me | solution 1 for Auto.aux_prod_cubeCorners_snoc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:02:05.936287+00:00
-- url     : https://prove2.me/submissions/8e556a88-cb4e-40e0-b61b-9a778ccfab7e

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {M : Type*} [CommMonoid M] (k : ℕ)
    (f : (Fin (k + 1) → Fin 2) → M) :
    (∏ h : Fin (k + 1) → Fin 2, f h) =
      ∏ h : Fin k → Fin 2, ∏ a : Fin 2, f (Fin.snoc h a) := by
  classical
  let e : (Fin k → Fin 2) × Fin 2 ≃ (Fin (k + 1) → Fin 2) :=
    (Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => Fin 2)
  calc
    (∏ h : Fin (k + 1) → Fin 2, f h) =
        ∏ ha : (Fin k → Fin 2) × Fin 2, f (Fin.snoc ha.1 ha.2) := by
      symm
      apply Fintype.prod_equiv e (fun ha => f (Fin.snoc ha.1 ha.2)) f
      intro ha
      rfl
    _ = ∏ h : Fin k → Fin 2, ∏ a : Fin 2, f (Fin.snoc h a) := by
      simpa using
        (Fintype.prod_prod_type (fun ha : (Fin k → Fin 2) × Fin 2 =>
          f (Fin.snoc ha.1 ha.2)))
end Auto
