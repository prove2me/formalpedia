-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgExhDec.DegreeP.W_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T03:08:42.736769+00:00
-- url     : https://prove2.me/submissions/0a65e529-8b47-480c-8f14-cf82c35914e0

import Mathlib
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_6a.hex_15.Def_GroundTheory_IdeleRoots_ConstantFrames_GaugeExistence_QdetSub
import Definitions.hex_7f.hex_32.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetDegree
import Theorems.hex_d6.hex_54.Thm_GlobalTheory_CompanionTheory_RgExhDec_DegreeP_Good_shift
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_d8.hex_93.Thm_GlobalTheory_LGrp_IsRatIn_shift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhDec GlobalTheory.CompanionTheory.RgExhDec.DegreeP
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J Formalism.REAL ReciprocityTheory.ChartRestriction.DS GlobalTheory.SmGL
variable {n : ℕ} {X : GMod n} {A : Matrix (Fin n) (Fin n) ℂ}
namespace GlobalTheory.CompanionTheory.RgExhDec.DegreeP
theorem _root_.solution (F : Filt X A) {Y : Matrix (Fin n) (Fin n) ℂ} {k : ℤ} (hw : A * Y - Y * A = (k : ℂ) • Y)
    {ψ : Module.Dual ℂ X.V} (hψ : ψ ∈ W F) : ψ ∘ₗ actM X.E Y ∈ W F := by
  obtain ⟨s, hs⟩ := hψ
  refine ⟨s - k, fun u hu => ?_⟩
  have := F.shift Y k hw (s - k) u hu
  rw [sub_add_cancel] at this
  exact hs _ this
end GlobalTheory.CompanionTheory.RgExhDec.DegreeP
