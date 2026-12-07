-- Prove2me | solution 1 for GlobalTheory.Core.Mi.PinModel.level_side
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T21:39:21.944104+00:00
-- url     : https://prove2.me/submissions/170a3248-e22d-4dab-bbd6-ae2df03903bd

import Mathlib
import Definitions.hex_2d.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsTransportAdelicCorrection
import Definitions.hex_ff.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryGroupAdelicClassesViaFiniteAdelicPart
import Definitions.hex_57.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsTransportAdelicCorrection
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.HidaSetting Formalism.L2.SG.RowsJoinPinned GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.Core.Rk GlobalTheory.Core.Mi
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Mi GlobalTheory.Core.Mi.PinModel
variable {D : D7} {u : D.what₂.Word}
variable {F₀ : ∀ u, Formalism.L2.Forms.Forms0 D u} (S : STrue D F₀) (d : GlobalTheory.SeeSaw.Dat D u)
namespace GlobalTheory.Core.Mi.PinModel
theorem _root_.solution (B : SBes S.X S.inst u d.c.ψ (D.sp.X 0)) (a₀ a : GA D (D.sp.X 0)) (ha : a ∈ Subgroup.center (GA D (D.sp.X 0)))
    (J : Set (GA D (D.sp.Y 0))) (χ : GA D (D.sp.Y 0) → ℂ) (x t₀ : GA D (D.sp.Y 0))
    (h : Matches S.X S.inst J χ (x⁻¹ * embA B.d B.o (a₀ * a) * t₀)) (k : GA D (D.sp.X 0)) :
    t₀⁻¹ * embA B.d B.o k * t₀ ∈ J ↔ x⁻¹ * embA B.d B.o (a₀ * k * a₀⁻¹) * x ∈ rowJ S.X S.inst := by
  rw [(h.2 _).1]
  have e1 : a₀ * k * a₀⁻¹ = (a₀ * a) * k * (a₀ * a)⁻¹ := by
    have := Subgroup.mem_center_iff.1 ha k
    rw [mul_assoc a₀ a k, ← this]; group
  have e : (x⁻¹ * embA B.d B.o (a₀ * a) * t₀)⁻¹⁻¹ * (t₀⁻¹ * embA B.d B.o k * t₀) * (x⁻¹ * embA B.d B.o (a₀ * a) * t₀)⁻¹ =
      x⁻¹ * embA B.d B.o (a₀ * k * a₀⁻¹) * x := by
    rw [e1, map_mul _ (a₀ * a * k), map_mul _ (a₀ * a) k, map_inv]; group
  rw [e]
end GlobalTheory.Core.Mi.PinModel
