-- Prove2me | solution 1 for PositivityTheory.ThKCT.Ad.schr_pure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:44:11.617489+00:00
-- url     : https://prove2.me/submissions/dfed29ef-f263-4abf-9298-faf116841c07

import Definitions.hex_82.hex_5b.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaUniq
import Definitions.hex_43.hex_8b.Def_Development_WeilBound_ThetaLifts_SmallCones_SliceArch
import Definitions.hex_bc.hex_ad.Def_Development_WeilBound_ThetaLifts_LatticeBasics_IsCompactIntV
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_85.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatDual
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_af.hex_c1.Def_Development_WeilBound_ThetaLifts_SmallCones_SliceAd
import Theorems.hex_5d.hex_e3.Thm_PositivityTheory_ThKCT_Ad_psi_eq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_9e.hex_a6.Thm_PositivityTheory_ThKCT_Arch_S_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT PositivityTheory.ThKCT.Ad
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField.mixedEmbedding
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.HeisSchA PositivityTheory.ThKCT.Arch
variable {F : Type} [Field F] [NumberField F] {κ κ₁ : Type} [Fintype κ] [Fintype κ₁]
namespace PositivityTheory.ThKCT.Ad
theorem _root_.solution {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) (w : (κ → AF F) × (κ → AF F)) (f : SInf F κ) (g : (κ → Af F) → ℂ) :
    schr ψ w (pureA F f g) = pureA F (S (aw0 F κ (ev2 w)) f) (fw ψ (fn2 w) g) := by
  funext x
  have h2 : qI F (⅟(2 : AF F)) = algebraMap ℝ _ (1 / 2 : ℝ) := by
    have e : qI F (⅟(2 : AF F)) * 2 = 1 := by rw [← map_ofNat (qI F) 2, ← map_mul, invOf_mul_self, map_one]
    have e' : algebraMap ℝ (mixedSpace F) (1 / 2 : ℝ) * 2 = 1 := by
      rw [← map_ofNat (algebraMap ℝ (mixedSpace F)) 2, ← map_mul, ← map_one (algebraMap ℝ (mixedSpace F))]; norm_num
    linear_combination (algebraMap ℝ (mixedSpace F) (1 / 2 : ℝ)) * e - qI F (⅟(2 : AF F)) * e'
  change ψ _ * (f (fun i => qI F ((x + w.1) i)) * g (fun i => p2 ((x + w.1) i))) =
    S (aw0 F κ (ev2 w)) f (fun i => qI F (x i)) * (finChar ψ ((fun i => p2 (x i)) ⬝ᵥ (fn2 w).2 + _) * g ((fun i => p2 (x i)) + (fn2 w).1))
  rw [S_apply, psi_eq hψ, ph]
  have e1 : (fun i => qI F ((x + w.1) i)) = (fun i => qI F (x i)) + (aw0 F κ (ev2 w)).1 := funext fun i => map_add _ _ _
  have e2 : (fun i => p2 ((x + w.1) i)) = (fun i => p2 (x i)) + (fn2 w).1 := funext fun i => map_add _ _ _
  have e3 : p2 (x ⬝ᵥ w.2 + ⅟(2 : AF F) * (w.1 ⬝ᵥ w.2)) =
      (fun i => p2 (x i)) ⬝ᵥ (fn2 w).2 + p2 (⅟(2 : AF F)) * ((fn2 w).1 ⬝ᵥ (fn2 w).2) := by
    rw [map_add, map_mul, RingHom.map_dotProduct, RingHom.map_dotProduct]; rfl
  have e4 : -(2 * Real.pi) * Algebra.trace ℝ (mixedSpace F) (qI F (x ⬝ᵥ w.2 + ⅟(2 : AF F) * (w.1 ⬝ᵥ w.2))) =
      (aw0 F κ (ev2 w)).2 (fun i => qI F (x i)) + (aw0 F κ (ev2 w)).2 (aw0 F κ (ev2 w)).1 / 2 := by
    rw [map_add, map_mul, RingHom.map_dotProduct, RingHom.map_dotProduct, h2, ← Algebra.smul_def, map_add, map_smul]
    change _ = -(2 * Real.pi) * Algebra.trace ℝ (mixedSpace F) ((qI F ∘ x) ⬝ᵥ (qI F ∘ w.2)) +
      -(2 * Real.pi) * Algebra.trace ℝ (mixedSpace F) ((qI F ∘ w.1) ⬝ᵥ (qI F ∘ w.2)) / 2
    rw [smul_eq_mul]; ring
  rw [e1, e2, e3, e4]
  ring
end PositivityTheory.ThKCT.Ad
