-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsFin.conv_hat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:18:44.120435+00:00
-- url     : https://prove2.me/submissions/93b173bb-77ce-4d83-bbfa-ef9ada689858

import Mathlib
import Definitions.hex_5d.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRhoX
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsConv
import Definitions.hex_16.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsFin
import Theorems.hex_b3.hex_14.Thm_Formalism_L2_SG_Pf_AllRowsFin_V_ne
import Theorems.hex_d5.hex_ce.Thm_Formalism_L2_SG_Pf_AllRowsFin_conv_sum
import Theorems.hex_f1.hex_f4.Thm_Formalism_L2_SG_Pf_AllRowsFin_rho_sec
import Theorems.hex_18.hex_9e.Thm_Formalism_L2_SG_Pf_AllRowsFin_val_hat
import Theorems.hex_9d.hex_1e.Thm_Formalism_L2_SG_Pf_AllRowsFin_qEquiv_out
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e3.hex_49.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_inv
import Theorems.hex_9d.hex_23.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_mul
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsFin
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RowDict Formalism.L2.SG.AllRowsOf Formalism.MainNotions.ArithmeticCylinders
  Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.Pf.AllRowsRhoX Formalism.L2.SG.Pf.AllRowsConv
variable {D : D7} (X : HidaSetting D)
variable {X} (hS : Function.Surjective (rhoX X))
include hS
namespace Formalism.L2.SG.Pf.AllRowsFin
theorem _root_.solution {f₁ f₂ : X.B.I.Gf → ℂ} (hf₁ : BiInv X f₁) (hf₂ : BiInv X f₂) (γ : G0g D.nd) :
    hat hS (X.B.I.convF X.B.μf f₁ f₂) γ = ∑ δ : G0g D.nd, hat hS f₁ δ * hat hS f₂ (δ⁻¹ * γ) := by
  haveI := instFintypeQ hS
  have key : ∀ q : KSub X.B.I ⧸ KgN X.B.I X.B.g,
      hat hS f₁ (qEquiv hS q) * hat hS f₂ ((qEquiv hS q)⁻¹ * γ) =
        (V X : ℂ) * ((V X : ℂ) * (f₁ ((q.out : KSub X.B.I) : X.B.I.Gf) *
          f₂ (((q.out : KSub X.B.I) : X.B.I.Gf)⁻¹ * (sec hS γ : X.B.I.Gf)))) := by
    intro q
    have hm : ((q.out : KSub X.B.I) : X.B.I.Gf)⁻¹ * (sec hS γ : X.B.I.Gf) ∈ X.B.I.Kset :=
      K_mul X.B.I (K_inv X.B.I (q.out : KSub X.B.I).2) (sec hS γ).2
    have e2 : rhoX X ⟨_, hm⟩ = (qEquiv hS q)⁻¹ * γ := by
      have : (⟨_, hm⟩ : KSub X.B.I) = (q.out)⁻¹ * sec hS γ := rfl
      rw [this, map_mul, map_inv, rho_sec, qEquiv_out]
    have h1 : hat hS f₁ (rhoX X q.out) = (V X : ℂ) * f₁ ((q.out : KSub X.B.I) : X.B.I.Gf) := by
      rw [val_hat hS hf₁ q.out]; field_simp [V_ne X]
    have h2 : hat hS f₂ (rhoX X ⟨_, hm⟩) = (V X : ℂ) * f₂ (((q.out : KSub X.B.I) : X.B.I.Gf)⁻¹ * (sec hS γ : X.B.I.Gf)) := by
      rw [val_hat hS hf₂ ⟨_, hm⟩]; field_simp [V_ne X]
    rw [qEquiv_out, ← qEquiv_out hS q, ← e2, qEquiv_out, h1, h2]
    ring
  calc hat hS (X.B.I.convF X.B.μf f₁ f₂) γ = (V X : ℂ) * X.B.I.convF X.B.μf f₁ f₂ (sec hS γ) := rfl
    _ = (V X : ℂ) * ((V X : ℂ) * ∑ q : KSub X.B.I ⧸ KgN X.B.I X.B.g, f₁ ((q.out : KSub X.B.I) : X.B.I.Gf) *
          f₂ (((q.out : KSub X.B.I) : X.B.I.Gf)⁻¹ * (sec hS γ : X.B.I.Gf))) := by rw [conv_sum X hf₁ hf₂]
    _ = ∑ q : KSub X.B.I ⧸ KgN X.B.I X.B.g, hat hS f₁ (qEquiv hS q) * hat hS f₂ ((qEquiv hS q)⁻¹ * γ) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => (key q).symm
    _ = ∑ δ : G0g D.nd, hat hS f₁ δ * hat hS f₂ (δ⁻¹ * γ) :=
      Fintype.sum_equiv (qEquiv hS).toEquiv _ _ (fun _ => rfl)
end Formalism.L2.SG.Pf.AllRowsFin
