-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.sphericalWhittaker_mul_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:54:58.873657+00:00
-- url     : https://prove2.me/submissions/be55eff6-9dd2-469f-baa3-5e46e7771e36

import Mathlib
import Definitions.hex_4d.hex_0d.Def_GroundTheory_AutomorphicForms_MacdonaldWhittaker
import Definitions.hex_af.hex_10.Def_GroundTheory_AutomorphicForms_MacdonaldWhittakerHecke
import Theorems.hex_32.hex_df.Thm_GroundTheory_Automorphic_Spherical_halfModulus_const
import Theorems.hex_d2.hex_fa.Thm_GroundTheory_Automorphic_Spherical_antitone_add_const_iff
import Theorems.hex_89.hex_81.Thm_GroundTheory_Automorphic_Spherical_schur_add_const
import Theorems.hex_d9.hex_6f.Thm_GroundTheory_Automorphic_Spherical_eq_iwasawa
import Theorems.hex_86.hex_74.Thm_GroundTheory_Automorphic_Spherical_evalAt_single
import Theorems.hex_12.hex_5f.Thm_GroundTheory_Automorphic_Spherical_iwasawaInt_mem
import Theorems.hex_5d.hex_78.Thm_GroundTheory_Automorphic_Spherical_iwasawaUnip_mem
import Theorems.hex_4a.hex_53.Thm_GroundTheory_Automorphic_Spherical_sphericalWhittaker_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra Finset
open scoped ValuativeRel Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "π" => (GLnLocal.uniformizer F : F)
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution {ψ₀ : AddChar F ℂ} (hψ₀ : ∀ x ∈ 𝒪[F], ψ₀ x = 1)
    (z : Fin n → ℂˣ) (g : GL (Fin n) F) (c : ℤ) :
    sphericalWhittaker ψ₀ z (g * torusPow F n (fun _ => c)) =
      monomialChar (fun _ : Fin n => c) z * sphericalWhittaker ψ₀ z g := by
  have hg := eq_iwasawa g
  have hu := iwasawaUnip_mem g
  have hk := iwasawaInt_mem g
  set u := iwasawaUnip g
  set e := iwasawaExponent F n g
  set k := iwasawaInt g
  have : g * torusPow F n (fun _ => c) = u * torusPow F n (e + fun _ => c) * k := by
    rw [hg, torusPow_add, mul_assoc, ← torusPow_const_comm c k]
    group
  rw [this, sphericalWhittaker_apply hψ₀ z hu hk, hg, sphericalWhittaker_apply hψ₀ z hu hk]
  by_cases he : Antitone e
  · rw [if_pos ((antitone_add_const_iff e c).2 he), if_pos he, halfModulus_add, halfModulus_const,
      schur_add_const, map_mul, monomial, evalAt_single, one_mul]
    ring
  · rw [if_neg (fun h => he ((antitone_add_const_iff e c).1 h)), if_neg he, mul_zero]
end GroundTheory.Automorphic.Spherical
