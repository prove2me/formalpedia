-- Prove2me | solution 1 for PI.MultFromLatWork.multBound_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:02:50.65253+00:00
-- url     : https://prove2.me/submissions/c9504a14-f5b3-42a9-950f-70acc50ad03c

import Mathlib
import Definitions.hex_39.hex_07.Def_Formalism_PeriodIntegrals_LatCountG
import Definitions.hex_4d.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeMultiplicity_EncardLeOfFinset
import Theorems.hex_13.hex_34.Thm_PI_MultFromLatWork_symD_inv
import Theorems.hex_1d.hex_85.Thm_PI_MultFromLatWork_encard_le_of_finset
import Theorems.hex_fe.hex_46.Thm_PI_MultFromLatWork_const_eq
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open Matrix
open scoped ENNReal
noncomputable section
open PI PI.MultFromLatWork
open Formalism.REAL
namespace PI.MultFromLatWork
theorem _root_.solution (hS : PI.SymDist) (I : Formalism.MainNotions.S.AutInst) (hL : PI.LatCountG.LatCount I) :
    PI.LatCountG.MultBound I := by
  intro r hr K' hK' x hx
  unfold Formalism.L2.SG.FoldBound.mult
  refine iSup_le fun y => ?_
  by_cases hne : ({γ : Formalism.MainNotions.LeviCoordinates.rr_GF I |
      x⁻¹ * ((γ : I.GA) * y) ∈ PI.LatCountG.Om I r (K' : Set I.Gf)} : Set _).Nonempty
  · obtain ⟨γ0, hγ0⟩ := hne
    apply encard_le_of_finset
    intro s hs
    let f : Formalism.MainNotions.LeviCoordinates.rr_GF I → I.GFset := fun γ =>
      ⟨(γ : I.GA) * (γ0 : I.GA)⁻¹,
        (Formalism.MainNotions.LeviCoordinates.rr_GF I).mul_mem γ.2 ((Formalism.MainNotions.LeviCoordinates.rr_GF I).inv_mem γ0.2)⟩
    have finj : Function.Injective f := by
      intro a b hab
      have hv : (a : I.GA) * (γ0 : I.GA)⁻¹ = (b : I.GA) * (γ0 : I.GA)⁻¹ := congrArg Subtype.val hab
      exact Subtype.ext (mul_right_cancel hv)
    have hcount := hL x x hx hx (fun v => 2 * r v) (fun v => by linarith [hr v])
      (s.map ⟨f, finj⟩) ?_
    · calc (s.card : ℝ) = ((s.map ⟨f, finj⟩).card : ℝ) := by rw [Finset.card_map]
        _ ≤ _ := hcount
        _ = _ := const_eq I r (PI.LatCountG.tau1 I x)
    · intro γ' hγ'
      rw [Finset.mem_map] at hγ'
      obtain ⟨γ, hγs, rfl⟩ := hγ'
      have hγ : x⁻¹ * ((γ : I.GA) * y) ∈ PI.LatCountG.Om I r (K' : Set I.Gf) := hs hγs
      have hid : x⁻¹ * ((γ : I.GA) * (γ0 : I.GA)⁻¹) * x =
          (x⁻¹ * ((γ : I.GA) * y)) * (x⁻¹ * ((γ0 : I.GA) * y))⁻¹ := by group
      show (x⁻¹ * ((γ : I.GA) * (γ0 : I.GA)⁻¹) * x).2 ∈ I.Kset ∧
        ∀ v, PI.symD (I.ε v) ((x⁻¹ * ((γ : I.GA) * (γ0 : I.GA)⁻¹) * x).1 v) ≤ 2 * r v
      rw [hid]
      obtain ⟨h1, h2⟩ := hγ
      obtain ⟨h1', h2'⟩ := hγ0
      refine ⟨hK' ?_, fun v => ?_⟩
      · simp only [Prod.snd_mul, Prod.snd_inv]
        exact K'.mul_mem h2 (K'.inv_mem h2')
      · simp only [Prod.fst_mul, Prod.fst_inv, Pi.mul_apply, Pi.inv_apply]
        calc PI.symD (I.ε v) ((x⁻¹ * ((γ : I.GA) * y)).1 v * ((x⁻¹ * ((γ0 : I.GA) * y)).1 v)⁻¹) ≤
            PI.symD (I.ε v) ((x⁻¹ * ((γ : I.GA) * y)).1 v) +
              PI.symD (I.ε v) (((x⁻¹ * ((γ0 : I.GA) * y)).1 v)⁻¹) := hS _ _ _ _
          _ = PI.symD (I.ε v) ((x⁻¹ * ((γ : I.GA) * y)).1 v) +
              PI.symD (I.ε v) ((x⁻¹ * ((γ0 : I.GA) * y)).1 v) := by rw [symD_inv]
          _ ≤ r v + r v := add_le_add (h1 v) (h1' v)
          _ = 2 * r v := by ring
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp
end PI.MultFromLatWork
