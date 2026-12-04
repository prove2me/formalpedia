-- Prove2me | solution 1 for PositivityTheory.ThKClose.Partner.Fam.sb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:42:08.073668+00:00
-- url     : https://prove2.me/submissions/80f030db-e363-4fae-ba96-26a634dc9c5a

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_eb.hex_0f.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_IsLocallyConstantFinprodEvalV
import Definitions.hex_3d.hex_b3.Def_Development_WeilBound_ThetaLifts_WeilDomination_MatchEx
import Theorems.hex_46.hex_b7.Thm_PositivityTheory_ThKClose_Partner_Fam_std
import Theorems.hex_76.hex_99.Thm_PositivityTheory_ThKG_hasCompactSupport_finprod
import Theorems.hex_bd.hex_f5.Thm_PositivityTheory_ThKG_isLocallyConstant_finprod_evalV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKClose PositivityTheory.ThKClose.Partner
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d : ℕ} {X : Spc F E n} {Y : Spc F E d}
namespace PositivityTheory.ThKClose.Partner
namespace Fam
theorem _root_.solution {M : Model σ X Y} {ψ : AddChar (AF F) ℂ} (hM : M.IsGood ψ) {φ} (h : Fam M φ) : finPartFn φ ∈ SB (Fin n × Fin d → Af F) :=
  ⟨PositivityTheory.ThKG.isLocallyConstant_finprod_evalV φ h.1 (h.std hM),
    PositivityTheory.ThKG.hasCompactSupport_finprod φ h.1 (h.std hM)⟩
end Fam
end PositivityTheory.ThKClose.Partner
