-- Prove2me | solution 1 for GlobalTheory.MixModel.Check.mixT_heis_incX
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:38:07.701225+00:00
-- url     : https://prove2.me/submissions/bf8b572f-1dbb-4080-a55d-a4a6e7936521

import Mathlib
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_20.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MixedModelTargetHeisenbergAnisotropicPart
import Theorems.hex_8e.hex_f2.Thm_GlobalTheory_MixModel_Check_symplOH_add_self
import Theorems.hex_aa.hex_bf.Thm_GlobalTheory_MixModel_HypDec_integrandT_eq
import Theorems.hex_b9.hex_69.Thm_GlobalTheory_MixModel_HypDec_integrandT_periodic
import Theorems.hex_40.hex_06.Thm_GlobalTheory_MixModel_HypDec_symplOH_incX_incX
import Theorems.hex_74.hex_f4.Thm_GlobalTheory_MixModel_HypDec_wittDecomp_sympl_inclIsotropic_inclAnisotropic
import Theorems.hex_35.hex_80.Thm_GlobalTheory_MixModel_covolOne_integral_add
import Theorems.hex_8f.hex_ae.Thm_GlobalTheory_MixModel_symplOH_skew
import Theorems.hex_c5.hex_35.Thm_GlobalTheory_OrientedHeis_symplOH_add_left
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MixModel GlobalTheory.MixModel.Check
open GlobalTheory.OrientedHeis HypDec
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
variable {S T T₀ : HSp D} {ρ : ℕ} (d : HypDec T T₀ ρ) (μ : Measure (Mx D ρ S.rank)) (𝓕 : Set (Mx D ρ S.rank))
variable {μ 𝓕}
theorem solution (hμ : IsCovolOne (ratMx D ρ S.rank) μ 𝓕) {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f)
    (ξ : Mx D ρ S.rank) (y : Mx D S.rank ρ) (w₀ : WO S T₀) :
    d.mixT S ψ μ 𝓕 (heisO ψ S T (d.incX S ξ) f) y w₀ =
      ψ (symplO S T (d.incAdj S y) (d.incX S ξ)) * d.mixT S ψ μ 𝓕 f y w₀ := by
  have h : symplOH S T (d.inc0 S w₀) (d.incX S ξ) = 0 := by rw [symplOH_skew, wittDecomp_sympl_inclIsotropic_inclAnisotropic, neg_zero]
  have h2 := covolOne_integral_add hμ
    (fun ξ => heisO ψ S T (d.incX S ξ) (heisO ψ S T (d.incAdj S y) (heisO ψ S T (d.inc0 S w₀) f)) 0)
    (d.integrandT_periodic hf y w₀) ξ
  rw [mixT, mixT, ← h2, ← integral_const_mul]
  congr 1; funext a
  simp only [integrandT_eq]
  simp only [heisO, map_add (d.incX S), symplOH_add_left, symplOH_incX_incX, h, add_zero, zero_add, ← mul_assoc,
    ← AddChar.map_add_eq_mul, ← symplOH_add_self, symplOH_skew S T (d.incAdj S y) (d.incX S ξ)]
  congr 2
  · abel
  · abel
