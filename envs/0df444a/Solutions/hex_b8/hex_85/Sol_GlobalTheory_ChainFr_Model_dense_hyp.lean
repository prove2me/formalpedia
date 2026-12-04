-- Prove2me | solution 1 for GlobalTheory.ChainFr.Model.dense_hyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:32:58.72157+00:00
-- url     : https://prove2.me/submissions/eb5a1a18-3e80-4672-afe1-c4b10a692a8c

import Mathlib
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_b6.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtYAndItYOfPair
import Definitions.hex_3a.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_LowVanishFockOfLowVanish
import Theorems.hex_d0.hex_93.Thm_GlobalTheory_ChainFr_Model_nonempty_fr
import Theorems.hex_47.hex_8b.Thm_GlobalTheory_ChainFr_Model_exists_vac
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f3.hex_f0.Thm_GlobalTheory_Ker_exists_infFam_and_stdChar
import Theorems.hex_4e.hex_8a.Thm_GlobalTheory_Size_exists_isCovolOne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.Chain GlobalTheory.Size GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators
open scoped ENNReal ComplexOrder
open GlobalTheory GlobalTheory.ChainFr GlobalTheory.ChainFr.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.ChainFr.Model
theorem _root_.solution (V W : HSp D) : ∃ (A : Fr V) (B : Fr W) (θ : InfFam D) (ψ : AddChar (AF D.host.F) ℂ)
    (μ : Measure (WO V W)) (𝓕 : Set (WO V W)) (f : WO V W → ℂ), IsStdChar D ψ (-1) ∧ IsInfFam θ ∧
      IsCovolOne (ratL W V) μ 𝓕 ∧ f ≠ 0 ∧ IsVacF ψ θ A B f := by
  obtain ⟨⟨θ, hθ⟩, ψ, hψ⟩ := GlobalTheory.Ker.exists_infFam_and_stdChar D
  obtain ⟨A⟩ := nonempty_fr V
  obtain ⟨B⟩ := nonempty_fr W
  obtain ⟨μ, 𝓕, hm⟩ := exists_isCovolOne V W
  obtain ⟨f, f0, hf, -⟩ := exists_vac A B hψ hθ
  exact ⟨A, B, θ, ψ, μ, 𝓕, f, hψ, hθ, hm, f0, hf⟩
end GlobalTheory.ChainFr.Model
