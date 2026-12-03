-- Prove2me | solution 1 for Formalism.L2.Col.princLev_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T06:59:49.386136+00:00
-- url     : https://prove2.me/submissions/e0d2c40f-7e78-418c-ae74-96df32987350

import Mathlib
import Definitions.hex_f1.hex_15.Def_Formalism_GL3MeanSquares_RationalMatrixPrimeOrderBound
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_24.hex_f8.Def_Formalism_HermitianLattices_HermitianLatticesProofs_AutFinite
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Theorems.hex_45.hex_47.Thm_P2M_Formalism_L2_Col_coe_pow__467d697eef11
import Theorems.hex_a8.hex_af.Thm_Formalism_L2_Col_coe_mem_stabEnd
import Theorems.hex_4d.hex_27.Thm_Formalism_L2_Col_MapsI_binom
import Theorems.hex_38.hex_63.Thm_Formalism_L2_Col_eq_zero_of_forall_mem_pow_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_63.hex_86.Thm_Formalism_L2_Col_Deco_Ok_ext_on
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module
variable {O E V : Type} [CommRing O] [Field E] [Algebra O E]
  [AddCommGroup V] [Module E V] [Module O V] [IsScalarTower O E V]
namespace Formalism.L2.Col
theorem _root_.solution [IsDomain O] [IsNoetherianRing O] [Module.IsTorsionFree O V]
    {w : Ideal O} (hw : w ≠ ⊤) {N : Submodule O V} (hN : N.FG)
    (hspan : Submodule.span E (N : Set V) = ⊤) {γ : V ≃ₗ[E] V} (hγ : γ ∈ princLev w N)
    {m : ℕ} (hm : ∃ a : O, a * (m : O) - 1 ∈ w) (hpow : γ ^ m = 1) : γ = 1 := by
  obtain ⟨hγN, hγw⟩ := hγ
  obtain ⟨a, ha⟩ := hm
  set X : Module.End E V := ((γ : V →ₗ[E] V) : Module.End E V) - 1 with hX
  have hXs : X ∈ stabEnd N := sub_mem (coe_mem_stabEnd hγN) (one_mem _)
  have h1 : (1 + X) ^ m = 1 := by
    rw [hX, add_sub_cancel, ← coe_pow', hpow]; rfl
  have step : ∀ r : ℕ, MapsI N (w ^ (r + 1)) X := by
    intro r
    induction r with
    | zero =>
      intro x hx
      have : X x = γ x - x := rfl
      rw [this]; simpa using hγw x hx
    | succ r ih =>
      intro x hx
      have hb := ih.binom hXs m x hx
      rw [h1, sub_self, zero_sub, LinearMap.neg_apply, LinearMap.smul_apply] at hb
      have hb' : m • X x ∈ (w ^ (r + 1 + 1)) • N := by
        have h2 : w ^ (r + 1) * w ^ (r + 1) ≤ w ^ (r + 1 + 1) := by
          rw [← pow_add]; exact Ideal.pow_le_pow_right (by omega)
        exact Submodule.smul_mono_left h2 (by simpa using hb)
      have e : X x = a • (m • X x) - (a * (m : O) - 1) • X x := by
        rw [sub_smul, one_smul, mul_smul, Nat.cast_smul_eq_nsmul]; abel
      rw [e]
      refine sub_mem (Submodule.smul_mem _ a hb') ?_
      rw [pow_succ' w (r + 1), Submodule.mul_smul]
      exact Submodule.smul_mem_smul ha (ih x hx)
  have hzero : ∀ x ∈ N, X x = 0 := by
    intro x hx
    refine eq_zero_of_forall_mem_pow_smul hw hN fun r => ?_
    cases r with
    | zero => simpa using hXs x hx
    | succ r => exact step r x hx
  have hX0 : X = 0 := by
    apply LinearMap.ext_on hspan
    intro x hx
    simpa using hzero x hx
  ext x
  have : X x = γ x - x := rfl
  rw [hX0] at this
  simpa using (sub_eq_zero.mp this.symm)
end Formalism.L2.Col
