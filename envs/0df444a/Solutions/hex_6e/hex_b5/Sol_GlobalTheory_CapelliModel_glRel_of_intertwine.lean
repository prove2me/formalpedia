-- Prove2me | solution 1 for GlobalTheory.CapelliModel.glRel_of_intertwine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:51:07.427144+00:00
-- url     : https://prove2.me/submissions/c8817363-f69d-4683-b5c5-db197da09c8b

import Mathlib
import Definitions.hex_54.hex_af.Def_Formalism_HermitianCurvature_StatementU
import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_66.hex_cd.Def_Formalism_HermitianCurvature_LetterProductDoubleDegreeCount
import Definitions.hex_37.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BaseIndexConstantInjective
import Definitions.hex_32.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationUnipotentWeylMeasure
import Definitions.hex_31.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QminorIntertwiningApply
import Definitions.hex_17.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CkOnInCCCongrOnGroup
import Definitions.hex_f9.hex_61.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_OperatorEabPreservesSmoothClassCCStatement
import Definitions.hex_2b.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliEigenRealToComplex
import Definitions.hex_0a.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliModuleModel
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_ae.hex_8a.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_pe_val
import Theorems.hex_42.hex_b6.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_ps_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.pe_val
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.ps_val



set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Finset
noncomputable section
open GlobalTheory
open GlobalTheory.CapelliModel
open Formalism.FourierDecayAlt.P.Qx5 Formalism.FourierDecayAlt.P.PBG
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
namespace GlobalTheory.CapelliModel
theorem _root_.solution {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {n : ℕ}
    (E : Fin n → Fin n → Module.End ℂ V) (E' : Fin n → Fin n → Module.End ℂ W) (ι : W →ₗ[ℂ] V)
    (hι : Function.Injective ι) (h : ∀ a b w, ι (E' a b w) = E a b (ι w)) (hE : GlRel E) : GlRel E' := by
  intro a b c d
  refine LinearMap.ext fun w => hι ?_
  have := LinearMap.congr_fun (hE a b c d) (ι w)
  simp only [LinearMap.sub_apply, Module.End.mul_apply, map_sub, h] at this ⊢
  rw [this]
  congr 1 <;> split_ifs <;> simp [h]
end GlobalTheory.CapelliModel
