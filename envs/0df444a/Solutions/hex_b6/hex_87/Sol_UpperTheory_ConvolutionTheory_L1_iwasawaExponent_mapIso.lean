-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.L1.iwasawaExponent_mapIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:30:30.855393+00:00
-- url     : https://prove2.me/submissions/31781806-8a6d-409e-b582-6443a5b4e1d8

import Mathlib
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
import Definitions.hex_f4.hex_3f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_SphIso
import Theorems.hex_1f.hex_c5.Thm_UpperTheory_ConvolutionTheory_L1_mapIso_mem_unipotent
import Theorems.hex_de.hex_89.Thm_UpperTheory_ConvolutionTheory_L1_mapIso_mem_integralGL
import Theorems.hex_4e.hex_ea.Thm_UpperTheory_ConvolutionTheory_L1_mapIso_torusPow
import Theorems.hex_dd.hex_2f.Thm_GroundTheory_Automorphic_Iwasawa_exists_eq_mul_torusPow_iwasawaExponent
import Theorems.hex_58.hex_a1.Thm_GroundTheory_Automorphic_Iwasawa_iwasawaExponent_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel
open GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.Spherical
open GroundTheory.Automorphic.HeckeAlgebra
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.L1
variable {F F' : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
variable {n : ℕ}
namespace UpperTheory.ConvolutionTheory.L1
theorem _root_.solution (c : F ≃+* F') (hv : ∀ x, c x ∈ 𝒪[F'] ↔ x ∈ 𝒪[F]) (g : GL (Fin n) F) :
    iwasawaExponent F' n (mapIso c n g) = iwasawaExponent F n g := by
  obtain ⟨u, hu, k, hk, h⟩ := exists_eq_mul_torusPow_iwasawaExponent F n g
  set l := iwasawaExponent F n g
  obtain ⟨k', hk', ht⟩ := mapIso_torusPow c hv l
  rw [h, map_mul, map_mul, ht,
    show mapIso c n u * (torusPow F' n l * k') * mapIso c n k = mapIso c n u * torusPow F' n l * (k' * mapIso c n k) by group]
  exact iwasawaExponent_eq F' n (mapIso_mem_unipotent c hu)
    ((integralGL F' n).mul_mem hk' (mapIso_mem_integralGL c hv hk))
end UpperTheory.ConvolutionTheory.L1
