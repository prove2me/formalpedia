-- Prove2me | solution 1 for GlobalTheory.Growth.isAuxiliaryPlaceFamily_of_onePlaceExtension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:53:54.854649+00:00
-- url     : https://prove2.me/submissions/4d7ed6c6-ded8-47be-8528-e77ec4c6c9ca

import Mathlib
import Definitions.hex_f2.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RepresentsOfComputes
import Definitions.hex_71.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetMemSpanAdjugate
import Definitions.hex_2e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOneOfMemProKer
import Definitions.hex_fc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CokEquivOfExact
import Definitions.hex_8f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffMemOfPowMul
import Definitions.hex_99.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffMemOfToLamMem
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevInductionGrowBoundOfPresentation
import Theorems.hex_39.hex_06.Thm_GlobalTheory_Growth_inj_ext
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_TwSys_SlopeTestRemainingChoices_empty


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
  GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet
open GlobalTheory GlobalTheory.Growth
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} {bkP : BKPh X}
  {i : X.Tw}
variable {s : X.Sig i} {M R n : ℕ} {d : PlE D.host → (GE N →* Multiplicative (ZMod (X.l i ^ M)))}
  {A : Finset (PlE D.host)} {L : Subgroup (GE N)} {z : GE N} {P : Fin R ⊕ Fin n → PlE D.host}
  {P' : Fin R ⊕ Fin (n + 1) → PlE D.host}
namespace GlobalTheory.Growth
theorem _root_.solution (h : SlopeTestRemainingChoices X i M A P' fun q => d (P' q)) (hE : Ext P P') : SlopeTestRemainingChoices X i M ∅ P fun q => d (P q) := by
  obtain rfl : P = fun q => P' (Sum.map id Fin.castSucc q) := funext fun q => (hE q).symm
  exact SlopeTestRemainingChoices.empty ⟨fun q => h.1 _, fun q q' hq => inj_ext (h.2.1 _ _ hq), fun q => h.2.2 _⟩
end GlobalTheory.Growth
