-- Prove2me | solution 1 for GlobalTheory.LocFrame.IsHermitianAuxiliaryVectorSystem.eq_locGL_embX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T21:41:39.337704+00:00
-- url     : https://prove2.me/submissions/f65a29e9-d731-47fb-ba29-c350fad25ed8

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_4c.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_StandardOrderExtendedBasisApplyLowBlock
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_56.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FourierJacobiAverage
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Definitions.hex_95.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalBasic
import Definitions.hex_75.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOfMemSB
import Definitions.hex_b1.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExDownExUpAndExUpExDown
import Definitions.hex_ba.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticValTauCompat
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardAdelicCharacterLocalComponentNeOne
import Definitions.hex_13.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MemLevelFunOfIsAutFun
import Definitions.hex_e6.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsHermitianAuxiliaryVectorSystemBesselVectors
import Theorems.hex_56.hex_db.Thm_GlobalTheory_LocFrame_comp_mulVec
import Theorems.hex_41.hex_7e.Thm_GlobalTheory_LocFrame_sandwich_mem
import Theorems.hex_fa.hex_4c.Thm_GlobalTheory_LocFrame_ext_by_one_mul
import Theorems.hex_cd.hex_b0.Thm_GlobalTheory_LocFrame_map_ext_by_one
import Theorems.hex_4c.hex_4e.Thm_GlobalTheory_LocFrame_tensAt_mem
import Theorems.hex_4e.hex_15.Thm_GlobalTheory_LocFrame_eq_locGL
import Theorems.hex_08.hex_88.Thm_GlobalTheory_LocFrame_IsHermitianAuxiliaryVectorSystem_proj_mul
import Theorems.hex_1c.hex_5f.Thm_GlobalTheory_LocFrame_IsHermitianAuxiliaryVectorSystem_proj_mulVec
import Theorems.hex_f9.hex_7a.Thm_GlobalTheory_LocFrame_IsScaled_cols_eq
import Theorems.hex_7f.hex_a9.Thm_GlobalTheory_LocFrame_map_piW_rat
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_5d.hex_bc.Thm_GlobalTheory_LocFrame_conj_mul_cols
import Theorems.hex_af.hex_09.Thm_GlobalTheory_LocFrame_map_piW_locGL
import Theorems.hex_13.hex_4f.Thm_GlobalTheory_LocFrame_mt_locGL_sub_one
import Theorems.hex_f5.hex_f0.Thm_GlobalTheory_RootEx_Radical_embX_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.SplitWeil
open GlobalTheory.AdelicU (splitProj compFin splitEquiv splitEquivIn splitHom isCMExt_host)
open GlobalTheory.EmbChart (tensAt atPlace idem)
open GlobalTheory.StepData (LatFrame reGL)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocFrame
variable {D : D7} {v : HeightOneSpectrum (𝓞 D.host.F)}
open GlobalTheory.RootEx (N embX)
variable {n : Type} [Fintype n] [DecidableEq n] {c : ℕ}
variable (V X : HSp D) (τ : D.host.E →ₐ[D.host.F] Fv D.host.F v)
  (jX : Matrix (Fin V.rank) (Fin X.rank) D.host.E) (a : ℕ → Fin V.rank → D.host.E)
  (γ : LatFrame (Fv D.host.F v) n (Fin X.rank)) (β : LatFrame (Fv D.host.F v) (n ⊕ Fin c) (Fin V.rank))
variable {V X τ jX a γ β} {κ : ℕ → D.host.E} {t : ℕ → Fv D.host.F v}
namespace GlobalTheory.LocFrame
namespace IsHermitianAuxiliaryVectorSystem
theorem _root_.solution (H : IsHermitianAuxiliaryVectorSystem c V X jX a κ) (hβ : IsAdapted V X τ jX a γ β) (g : GL n (Fv D.host.F v))
    {x : GA D V} (hx : mt V x = 1 + rat jX ⬝ (mt X (locGL X τ γ g) - 1) ⬝ rat (X.gram⁻¹ * (jXᴴ * V.gram))) :
    x = locGL V τ β (embX c g) := by
  obtain ⟨t, h⟩ := hβ
  refine eq_locGL τ V β (fun i j => ?_) ?_
  · rw [hx, add_sub_cancel_left]
    refine sandwich_mem _ _ _ (fun i j => ?_) i j
    rw [mt_locGL_sub_one]
    exact tensAt_mem _
  have h6 : (X.gram⁻¹ * (jXᴴ * V.gram)).map τ * (Matrix.of fun y (i : Fin c) => t i * τ (a i y)) = 0 := by
    funext y i
    have := congrFun (mulVec_smul ((X.gram⁻¹ * (jXᴴ * V.gram)).map τ) (t i) (τ ∘ a i)) y
    rw [← comp_mulVec, H.proj_mulVec i.2, Pi.smul_apply, Function.comp_apply, Pi.zero_apply, map_zero, smul_zero] at this
    exact this
  rw [hx, map_ext_by_one, map_piW_rat, map_piW_rat, map_piW_locGL, h.cols_eq, GlobalTheory.RootEx.Radical.embX_val]
  exact ext_by_one_mul (H.proj_mul τ) h6 (conj_mul_cols γ g)
end IsHermitianAuxiliaryVectorSystem
end GlobalTheory.LocFrame
