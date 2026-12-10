-- Prove2me | solution 1 for GlobalTheory.SplitScalRight.linModel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T06:08:31.616474+00:00
-- url     : https://prove2.me/submissions/792bbd46-509e-4348-91f5-13fed9a57344

import Mathlib
import Definitions.hex_db.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocFieldLP
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_0e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSBZero
import Definitions.hex_97.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslationInvariantFunctional
import Definitions.hex_4e.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxSymplecticWeilAction
import Theorems.hex_04.hex_8b.Thm_GlobalTheory_SplitScalRight_right_action_eq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_20.hex_0a.Thm_GlobalTheory_GlEmbed_hY
import Theorems.hex_29.hex_d6.Thm_GlobalTheory_LinWAt_exists_isLinW
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_93.hex_ba.Thm_GlobalTheory_LocalOpsW_acts_exists
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_9a.hex_c7.Thm_GlobalTheory_LocalUnitSubgroupClosure_one_mem_UAt
import Theorems.hex_e0.hex_d2.Thm_GlobalTheory_SplitTransportPair_exists_isLinW
import Theorems.hex_1b.hex_2f.Thm_GlobalTheory_SplitTransportPair_one_mem_UAt
import Theorems.hex_a7.hex_f5.Thm_GlobalTheory_SplitTransport_exists_isLinW
import Theorems.hex_59.hex_84.Thm_GlobalTheory_SplitUnitLift_liftU_mem_UAt
import Theorems.hex_10.hex_0e.Thm_GlobalTheory_SplitUnitLift_liftU_piW
import Theorems.hex_ec.hex_56.Thm_GlobalTheory_ThK_LocalOps_acts_exists
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.LiftPair
open GlobalTheory.LatVac GlobalTheory.MixedForm
open scoped Matrix TensorProduct GlobalTheory.VacAny
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.SplitScalRight
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
  {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
namespace GlobalTheory.SplitScalRight
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), GlobalTheory.ThK.KP → ∀ (hcm : IsCMExt F E σ) (ψ : AddChar (AF F) ℂ), IsStd ψ → ∀ (n m : ℕ) (JX : Matrix (Fin n) (Fin n) E) (JY : Matrix (Fin m) (Fin m) E), (∀ i j, σ (JX j i) = JX i j) → JX.det ≠ 0 → ∀ (hY : ∀ i j, σ (JY j i) = -JY i j) (hYd : JY.det ≠ 0) (co : Darboux (symp (R := AF F) (cA σ) (-1) (incM F JX) (incM F JY)) (Fin n × Fin m)), (∀ x : Matrix (Fin n) (Fin m) E, ∃ y z : Fin n × Fin m → F, co.e (incM F x) = (fun k => algebraMap F (AF F) (y k), fun k => algebraMap F (AF F) (z k))) → ∀ χX χY : Chr F E, IsHecke F E χX → IsHecke F E χY → ∀ om : UA σ JX × UA σ JY →* Module.End ℂ ((Fin n × Fin m → AF F) → ℂ), IsUWeilPair (cA σ) (adeleClass F) ψ (-1) (incM F JX) (incM F JY) co χX χY om → ∀ (v : Pl F) (τ : E →ₐ[F] Fv F v), ∃ ι : ((Fin n × Fin m → Fv F v) → ℂ) →ₗ[ℂ] (Matrix (Fin n) (Fin m) (Fv F v) → ℂ), Set.BijOn ι (SB (Fin n × Fin m → Fv F v) : Set _) (GlobalTheory.SplitWeil.SB (Matrix (Fin n) (Fin m) (Fv F v)) : Set _) ∧ ∀ (h : GL (Fin m) (Fv F v)), ∀ φ ∈ SB (Fin n × Fin m → Fv F v), ∃ φ₁ ∈ SB (Fin n × Fin m → Fv F v), ι φ₁ = modelA (chrW χX τ) n h (ι φ) ∧ Acts (evFin F v) (om (1, liftSk hcm τ JY hY hYd h)) φ φ₁ := by
  intro F E _ _ _ _ _ σ _ hcm ψ hψ n m JX JY hX hXd hY hYd co _ χX χY _ _ om hom v τ
  let X : Spc F E n := ⟨JX, ⊥, fun _ => 0, fun _ => 1⟩
  let W : Spc F E m := ⟨JY, ⊥, fun _ => 0, fun _ => 1⟩
  let M : Model σ X W := ⟨co, fun _ _ => 0, 0, ∅⟩
  have hW : M.IsWeil ψ χX χY om := hom
  obtain ⟨ι, hι⟩ := GlobalTheory.SplitTransportPair.exists_isLinW hcm M ψ hψ hX hXd hY hYd v τ
  refine ⟨ι, hι.bij, fun h φ hφ => ?_⟩
  have hg : liftSk hcm τ JY hY hYd h ∈ UAt σ W (evFin F v) := GlobalTheory.SplitUnitLift.liftU_mem_UAt hcm τ W (-1) _ _ h
  obtain ⟨φ₁, hφ₁, hA⟩ := GlobalTheory.LocalOpsW.acts_exists hψ hW v (1, liftSk hcm τ JY hY hYd h)
    (GlobalTheory.SplitTransportPair.one_mem_UAt X v) hg φ hφ
  exact ⟨φ₁, hφ₁, right_action_eq hcm M ψ hψ hX hXd hY hYd χX χY om hW τ ι hι _ hg h
    (GlobalTheory.SplitUnitLift.liftU_piW hcm τ JY (-1) _ _ h) φ hφ φ₁ hA, hA⟩
end GlobalTheory.SplitScalRight
