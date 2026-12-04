-- Prove2me | solution 1 for Formalism.IndefR.CxPass.In3.epM_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:16:20.528146+00:00
-- url     : https://prove2.me/submissions/2d7281f5-7538-46fe-ba1f-d6e163377c58

import Mathlib
import Definitions.hex_9f.hex_79.Def_Formalism_LocalToGlobal_IndefiniteReal_InBlock
import Definitions.hex_1f.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSand
import Definitions.hex_ec.hex_34.Def_Formalism_LocalToGlobal_IndefiniteReal_RowGSurj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.IndefR.CxPass.In3
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
  (I : In3 K G Pl0 I0 Ty T m)
variable {I} {s : ℕ} (hH : I.Hyp s)
include hH
namespace Formalism.IndefR.CxPass.In3
theorem _root_.solution (hρ : I.PRho) (P : Subgroup G) (ψ : P →* Kˣ) : I.epM P ψ * I.epM P ψ = I.epM P ψ := by
  obtain ⟨h1, hm, -⟩ := hρ s hH
  letI : Fintype P := Fintype.ofFinite P
  have hmul : ∀ h k : P, ((((ψ h)⁻¹ : Kˣ) : K) • I.ρf (h : G)) * ((((ψ k)⁻¹ : Kˣ) : K) • I.ρf (k : G)) =
      (((ψ (h * k))⁻¹ : Kˣ) : K) • I.ρf ((h * k : P) : G) := by
    intro h k
    first
    | rw [smul_mul_smul_comm]
    | rw [smul_mul_smul]
    rw [← hm, Subgroup.coe_mul, map_mul, mul_inv, Units.val_mul]
  have hSS : (∑ h : P, (((ψ h)⁻¹ : Kˣ) : K) • I.ρf (h : G)) * (∑ h : P, (((ψ h)⁻¹ : Kˣ) : K) • I.ρf (h : G)) =
      (Fintype.card P : K) • ∑ h : P, (((ψ h)⁻¹ : Kˣ) : K) • I.ρf (h : G) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, hmul]
    have e : ∀ h : P, ∑ k : P, (((ψ (h * k))⁻¹ : Kˣ) : K) • I.ρf ((h * k : P) : G) =
        ∑ k : P, (((ψ k)⁻¹ : Kˣ) : K) • I.ρf (k : G) :=
      fun h => Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun k => rfl)
    simp_rw [e]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul K]
  unfold epM
  first
  | rw [smul_mul_smul_comm, hSS, smul_smul]
  | rw [smul_mul_smul, hSS, smul_smul]
  congr 1
  have hne : (Fintype.card P : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Nat.card_eq_fintype_card]
  field_simp
end Formalism.IndefR.CxPass.In3
