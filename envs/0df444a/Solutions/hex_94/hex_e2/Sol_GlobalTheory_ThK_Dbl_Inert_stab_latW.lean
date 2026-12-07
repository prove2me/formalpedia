-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Inert.stab_latW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:40:06.805184+00:00
-- url     : https://prove2.me/submissions/4a8e91da-2d39-4f2a-b6cb-3144e53daa76

import Definitions.hex_15.hex_74.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HodgeTateFromSandwich
import Definitions.hex_9f.hex_14.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasMain
import Definitions.hex_5b.hex_79.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_LocpairAlg
import Definitions.hex_0f.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharactersAgreeInertUnramified
import Definitions.hex_6c.hex_e4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocUnrInertA
import Theorems.hex_f5.hex_34.Thm_GlobalTheory_ThK_Dbl_Inert_latW_le
import Theorems.hex_b1.hex_c0.Thm_GlobalTheory_ThK_Dbl_Inert_idem_mem
import Theorems.hex_49.hex_97.Thm_GlobalTheory_EmbChart_atPlace_mul_right
import Theorems.hex_fc.hex_50.Thm_GlobalTheory_EmbChart_evFin_atPlace
import Theorems.hex_dd.hex_c8.Thm_GlobalTheory_Orb_SplitAt_idem_mem
import Theorems.hex_0e.hex_4b.Thm_PositivityTheory_ThKH_Iwas_at_mulVec_right
import Theorems.hex_d1.hex_68.Thm_PositivityTheory_ThKH_Locrep_idem_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Inert
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.LFun.InertChart PositivityTheory.ThK PositivityTheory.ThKH.Iwas PositivityTheory.ThKH.Locpair PositivityTheory.ThKH.Locrep
open GlobalTheory.EmbChart (atPlace evFin_atPlace atPlace_mul_right tensAt)
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {v : Pl F} {w : HeightOneSpectrum (𝓞 E)} {Y : Spc F E n}
omit [NumberField E]
namespace GlobalTheory.ThK.Dbl.Inert
theorem _root_.solution {g : Matrix (Fin n) (Fin n) (AE F E)} (hat : ∀ z ∈ latW Y v, At (evFin F v) z) :
    (∀ z ∈ latHat Y, At (evFin F v) z → g *ᵥ z ∈ latHat Y) ↔ ∀ z ∈ latW Y v, g *ᵥ z ∈ latW Y v :=
  ⟨fun h z hz => idem_smul (at_mulVec_right g (hat z hz)) ▸ idem_mem (h z (latW_le hz) (hat z hz)),
    fun h z hz ha => latW_le (h z (idem_smul ha ▸ idem_mem hz))⟩
end GlobalTheory.ThK.Dbl.Inert
