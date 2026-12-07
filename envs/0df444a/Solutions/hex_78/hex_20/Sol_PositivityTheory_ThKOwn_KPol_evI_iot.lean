-- Prove2me | solution 1 for PositivityTheory.ThKOwn.KPol.evI_iot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:23:41.053564+00:00
-- url     : https://prove2.me/submissions/418bba5d-80a9-40da-af4d-4916f04d5655

import Mathlib
import Definitions.hex_b0.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PureEqPureA
import Definitions.hex_69.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzHeisLine
import Definitions.hex_0a.hex_20.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopology
import Definitions.hex_18.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SchurTranslationsCharacters
import Definitions.hex_7c.hex_67.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WeilRepresentationQuadraticDatum
import Definitions.hex_80.hex_44.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_BoundMulTranslate
import Definitions.hex_60.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAddCharSymplecticLocalLatticeEqOne
import Definitions.hex_7b.hex_ac.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_SchwartzDqTendsto
import Definitions.hex_74.hex_85.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_PolynomialFunctionalEvalContinuous
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_3a.hex_34.Thm_Formalism_L2_Pj_evI_add
import Theorems.hex_cd.hex_6b.Thm_GlobalTheory_CompanionTheory_AgreeO_Sys_HeisD_evI_add
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.CompanionTheory.Ar.RT.Inj
open scoped SchwartzMap LineDeriv
noncomputable section
open PositivityTheory PositivityTheory.ThKOwn PositivityTheory.ThKOwn.KPol
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RT
variable {F : Type} [Field F] [NumberField F]
variable {E : Type} [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d : ℕ} {Y : Spc F E n} {W : Spc F E d}
variable {M : Model σ Y W} {ψ : AddChar (AF F) ℂ} {om : Rep σ Y W} {k : UA σ W.J}
namespace PositivityTheory.ThKOwn.KPol
theorem _root_.solution (X : Fin n × Fin d → AF F) (p : Fin n × Fin d → Af F) :
    (fun i => evI F ((X + iot p) i)) = fun i => evI F (X i) := by
  funext i
  have : evI F (iot p i) = 0 := map_zero (InfiniteAdeleRing.ringEquiv_mixedSpace F)
  rw [Pi.add_apply, GlobalTheory.CompanionTheory.AgreeO.Sys.HeisD.evI_add, this, add_zero]
end PositivityTheory.ThKOwn.KPol
