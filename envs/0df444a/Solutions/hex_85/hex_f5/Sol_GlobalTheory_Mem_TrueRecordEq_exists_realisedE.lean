-- Prove2me | solution 1 for GlobalTheory.Mem.TrueRecordEq.exists_realisedE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:18:08.215484+00:00
-- url     : https://prove2.me/submissions/740ce261-8a30-4cf1-befb-96b2ebb46b31

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_49.hex_28.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSplittingCharacterSelf
import Definitions.hex_69.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemberPeriodAtTrivialPositionSpec
import Definitions.hex_fe.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRealisedE
import Theorems.hex_da.hex_db.Thm_GlobalTheory_Mem_TrueRecordEq_realisesE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.TrueRecordEq
open GlobalTheory.Mem.TrueRecord
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfF D}
namespace GlobalTheory.Mem.TrueRecordEq
theorem _root_.solution : ∀ D : D7, PetInt D → TopInt D → BesInt D → LiftAut D → LiftAutEq D → ∀ (θ : InfF D), IsInfFam θ → ∀ (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∀ (Wf : WeilFun D ψ), Wf.EqRank → ∀ (Tw : Tow D) (Rc : RecFun D θ ψ), ∃ (X : ThetaX D) (T : ThetaTied D X) (W : WeilTied D X T) (B : BesselTied D X T W) (h : W.ψ = ψ), RealisesE (θ := θ) B (h ▸ Wf) Tw (h ▸ Rc) := by
  intro D hP hT hB hL hE θ hθ ψ hψ Wf hW Tw Rc
  exact ⟨_, _, _, recBE hP hT hB hL hE hθ hψ Wf hW Tw Rc, rfl, realisesE hP hT hB hL hE hθ hψ Wf hW Tw Rc⟩
end GlobalTheory.Mem.TrueRecordEq
