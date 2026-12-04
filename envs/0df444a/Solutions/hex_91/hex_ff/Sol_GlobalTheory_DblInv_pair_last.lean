-- Prove2me | solution 1 for GlobalTheory.DblInv.pair_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T03:26:06.992582+00:00
-- url     : https://prove2.me/submissions/56f11418-3b50-4e08-834a-12f09b034b8d

import Mathlib
import Definitions.hex_22.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ToOneSucc
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricPositionsDoubleIntegralExistsUnique
import Definitions.hex_9e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiTargetBilinearFormIntegral
import Definitions.hex_74.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatSelfAverageHeisenberg
import Definitions.hex_ce.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemFourierJacobiSubgroupIffParabolicMulColumn
import Definitions.hex_95.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalBasic
import Definitions.hex_75.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOfMemSB
import Definitions.hex_61.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAvgForm
import Theorems.hex_7f.hex_ab.Thm_GlobalTheory_DblInv_app_smul
import Theorems.hex_3e.hex_3b.Thm_P2M_GlobalTheory_DblInv_om_smul__686a4fb7401b
import Theorems.hex_73.hex_83.Thm_GlobalTheory_DblInv_opEFJ_smul
import Theorems.hex_ad.hex_9f.Thm_GlobalTheory_DblInv_tInt_left
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ca.hex_58.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FourierJacobiAverage_app_coe
import Theorems.hex_b5.hex_34.Thm_GlobalTheory_PosOneIntegral_omRight_apply
import Theorems.hex_0e.hex_ea.Thm_GlobalTheory_PosOne_avg_self_and_props
import Theorems.hex_75.hex_f4.Thm_GlobalTheory_RootEx_Radical_exists_of_mem_R
import Theorems.hex_9d.hex_f7.Thm_GlobalTheory_RootEx_Unfolding_omR_mul
import Theorems.hex_3b.hex_78.Thm_GlobalTheory_RootEx_Unfolding_omR_smooth
import Theorems.hex_24.hex_ba.Thm_GlobalTheory_RootEx_Unfolding_omR_val
import Theorems.hex_0a.hex_9a.Thm_GlobalTheory_RootEx_Unfolding_orbit_locallyConstant
import Theorems.hex_30.hex_ef.Thm_GlobalTheory_RootEx_VolN_exists_of_mem_R
import Theorems.hex_58.hex_26.Thm_GlobalTheory_SplitWeil_Model_om_mem_SB
import Theorems.hex_fa.hex_90.Thm_GlobalTheory_SplitWeil_Model_om_mul
import Theorems.hex_74.hex_ec.Thm_GlobalTheory_SplitWeil_om_mem_SB
import Theorems.hex_1d.hex_89.Thm_GlobalTheory_SplitWeil_om_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.PosOneIntegral.omRight_apply



set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.PosOne
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ IsFJ Represents RFJ app_coe)
open GlobalTheory.RootEx.Unfolding (omR omR_val omR_mul omR_smooth orbit_locallyConstant opL)
noncomputable section
open GlobalTheory GlobalTheory.DblInv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [MeasurableSpace k] [BorelSpace k]
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {c : ℕ}
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable {n₀ n₁ n₂ : Type} [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
namespace GlobalTheory.DblInv
theorem _root_.solution {ρ : ℕ} (hcρ : c + 1 = 2 * ρ) {ψ : AddChar k Circle} (hψ : Continuous ψ) (hψ1 : ψ ≠ 1)
    {ν : Measure k} (hν : IsSelfDual ψ ν) {μ : kˣ →* ℂˣ} (hμ : IsOpen (μ.ker : Set kˣ))
    {τ : Representation ℂ (GL (n ⊕ Fin c) k) A} {B : SB (Matrix n n' k) →ₗ[ℂ] A →ₗ[ℂ] ℂ} (hB : BilPos ψ μ ρ τ B) (F : A)
    (Φ : SB (Matrix (n ⊕ Fin c) (n' ⊕ Fin (c + 1)) k)) (j : GL (n ⊕ Fin c) k) (l : ℂˣ)
    (h1 : om μ 1 j Φ.1 = ((l⁻¹ : ℂˣ) : ℂ) • Φ.1) (h2 : τ j F = (l : ℂ) • F) {r : GL (n ⊕ Fin c) k} (hr : r ∈ R k n c ρ)
    (x : GL (n' ⊕ Fin (c + 1)) k) (y : GL (n ⊕ Fin c) k) (Φ₀ : SB (n' → k)) :
    app B (opEFJ ψ ν ρ Φ₀.1 (om μ x (r * y * j) Φ.1)) (τ (r * y * j) F) = app B (opEFJ ψ ν ρ Φ₀.1 (om μ x y Φ.1)) (τ y F) := by
  have := hν.1
  have e := om_mul μ x 1 (r * y) j Φ.1
  rw [mul_one] at e
  have s1 : app B (opEFJ ψ ν ρ Φ₀.1 (om μ x (r * y * j) Φ.1)) (τ (r * y * j) F) =
      app B (opEFJ ψ ν ρ Φ₀.1 (om μ x (r * y) Φ.1)) (τ (r * y) F) := by
    rw [e, h1, om_smul', opEFJ_smul, app_smul _ (Units.ne_zero _), map_mul τ (r * y), Module.End.mul_apply, h2, map_smul,
      map_smul, LinearMap.smul_apply, smul_smul]
    simp
  let Φ' : SB (Matrix (n ⊕ Fin c) (n' ⊕ Fin (c + 1)) k) := ⟨om μ x 1 Φ.1, om_mem_SB μ x 1 Φ.2⟩
  obtain ⟨hmem, hop, -⟩ := (avg_self_and_props k n n' c ρ (by omega) (by omega) ψ hψ hψ1 ν hν μ hμ Φ').2 Φ₀
  have s2 : ∀ h, app B (opEFJ ψ ν ρ Φ₀.1 (om μ x h Φ.1)) (τ h F) = tInt ψ ν μ ρ τ B F (⟨_, hmem⟩ : SB _).1 h := by
    intro h
    have e := om_mul μ 1 x h 1 Φ.1
    rw [one_mul, mul_one] at e
    unfold tInt
    rw [hop h, e]
  obtain ⟨g, u, hu, rfl⟩ := Radical.exists_of_mem_R hr
  rw [s1, s2, s2, tInt_left (by omega) (by omega) hψ ν μ hB F _ g u hu]
  have : (c : ℝ) + 1 - 2 * ρ = 0 := by
    have : ((c + 1 : ℕ) : ℝ) = ((2 * ρ : ℕ) : ℝ) := by rw [hcρ]
    push_cast at this
    linarith
  rw [this]
  simp
end GlobalTheory.DblInv
