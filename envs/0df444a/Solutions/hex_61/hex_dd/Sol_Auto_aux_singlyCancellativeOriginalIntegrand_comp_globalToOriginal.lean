-- Prove2me | solution 1 for Auto.aux_singlyCancellativeOriginalIntegrand_comp_globalToOriginal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:27:32.025492+00:00
-- url     : https://prove2.me/submissions/bba15f78-6a8c-41d8-94c4-8adc23717eda

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_73.hex_1a.Thm_Auto_aux_prismCoordinates_kernelArguments

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (rho : KKernel k) (phi : ℝ → ℝ)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    aux_singlyCancellativeOriginalIntegrand n k hk hkn rho phi F ∘
      aux_singlyCancellativeGlobalToOriginal n k hkn =
        aux_singlyCancellativeGlobalOriginalIntegrand n k hk hkn rho phi F := by
  funext p
  rcases p with ⟨⟨⟨u, s⟩, q⟩, z⟩
  change rho
      ((aux_prismCoordinates n k hkn (u, (s, z))).1.2 -
        (aux_prismCoordinates n k hkn (u, (s, z))).1.1,
        coordinateSum (aux_prismCoordinates n k hkn (u, (s, z))).1.1 +
          coordinateSum (aux_prismCoordinates n k hkn (u, (s, z))).2 - q) * phi q *
      (∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
        F (prismIndex hk hkn i)
          (prismPoint hk hkn (aux_prismCoordinates n k hkn (u, (s, z))).1
            (aux_prismCoordinates n k hkn (u, (s, z))).2 h i)) =
      rho (u, s - q) * phi q *
      (∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
        F (prismIndex hk hkn i)
          (aux_prismPullback n k hkn h i u s z))
  have hargs := aux_prismCoordinates_kernelArguments n k hkn u s z
  have hu : (aux_prismCoordinates n k hkn (u, (s, z))).1.2 -
      (aux_prismCoordinates n k hkn (u, (s, z))).1.1 = u :=
    congrArg Prod.fst hargs
  have hs : coordinateSum (aux_prismCoordinates n k hkn (u, (s, z))).1.1 +
      coordinateSum (aux_prismCoordinates n k hkn (u, (s, z))).2 = s :=
    congrArg Prod.snd hargs
  rw [hu, hs]
  congr 1
end Auto
