-- Prove2me | solution 1 for GlobalTheory.RealType.exists_realFr_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:12:09.582504+00:00
-- url     : https://prove2.me/submissions/1c41f48d-ed55-4b36-b829-8f86ed970d57

import Mathlib
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_StepUnfold
import Definitions.hex_40.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ForallEventuallyFinLocIff
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StatementWithTransposeOfBranching
import Definitions.hex_d5.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsRealFnNeZero
import Theorems.hex_73.hex_05.Thm_GlobalTheory_RealType_realFr_toInf
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_08.hex_34.Thm_GlobalTheory_CoefModel_conj_unitary
import Theorems.hex_0f.hex_f4.Thm_GlobalTheory_CoefModel_realGL_laws
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_60.hex_c8.Thm_GlobalTheory_Mem_InfGroup_conj_unitary
import Theorems.hex_e4.hex_63.Thm_GlobalTheory_MixedSignature_conj_unitary
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_4e.hex_0b.Thm_GlobalTheory_UnitaryLift_conj_unitary
import Theorems.hex_0c.hex_c3.Thm_GlobalTheory_VolPairExists_conj_unitary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj
open GlobalTheory.CoefModel (realGL)
open GlobalTheory.AutMult (toFin toInf)
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.RealType
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Type}
variable (θ : InfFam D) (V : HSp D) (lam : D.what₂.Tau → DomWeight V.rank) (B : D.what₂.Tau → GL (Fin V.rank) ℂ)
variable {V}
variable {θ} (hθ : IsInfFam θ)
include hθ
variable {B}
namespace GlobalTheory.RealType
theorem _root_.solution (hB : ∀ τ, (B τ).1ᴴ * V.gram.map (tauE D τ) * (B τ).1 = 1) (u : D.what₂.Tau → GL (Fin V.rank) ℂ)
    (hu : ∀ τ, (u τ).1 ∈ Matrix.unitaryGroup (Fin V.rank) ℂ) : ∃ k : GinfC V, realFr θ V B k = u := by
  obtain ⟨h, e⟩ := (GlobalTheory.CoefModel.realGL_laws hθ V).2 (B * u * B⁻¹) fun τ => GlobalTheory.CoefModel.conj_unitary (hB τ) (hu τ)
  exact ⟨toInf V h, by rw [realFr_toInf, realFr_apply, e]; group⟩
end GlobalTheory.RealType
