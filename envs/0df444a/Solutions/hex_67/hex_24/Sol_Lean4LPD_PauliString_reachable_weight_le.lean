-- Prove2me | solution 1 for Lean4LPD.PauliString.reachable_weight_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:12:58.948388+00:00
-- url     : https://prove2.me/submissions/0d7d95c5-c429-4254-a79f-bbf7b1d1971c

module
public import Definitions.hex_3f.hex_9d.Def_LeanPool_LowWeightPauliDynamics_Pauli_Weight
public import Definitions.hex_f0.hex_10.Def_LeanPool_LowWeightPauliDynamics_Pauli_LayerWitness
public import Theorems.hex_7d.hex_57.Thm_Lean4LPD_PauliString_support_phaseMul
public import Theorems.hex_c5.hex_cb.Thm_Lean4LPD_PauliString_self_mem_branch
public import Theorems.hex_bb.hex_a1.Thm_Lean4LPD_PauliString_oneLayer_nil
public import Theorems.hex_b1.hex_d8.Thm_Lean4LPD_PauliString_oneLayer_cons
public import Theorems.hex_bd.hex_72.Thm_Lean4LPD_PauliString_reachable_nil
public import Theorems.hex_66.hex_0c.Thm_Lean4LPD_PauliString_reachable_cons
public import Theorems.hex_0f.hex_3d.Thm_Lean4LPD_PauliString_cover_nil
public import Theorems.hex_87.hex_86.Thm_Lean4LPD_PauliString_layer_weight_le
public import Theorems.hex_78.hex_ad.Thm_Lean4LPD_PauliString_mem_antiSites
public import Theorems.hex_86.hex_17.Thm_Lean4LPD_PauliString_mem_support
public import Theorems.hex_d5.hex_74.Thm_Lean4LPD_PauliString_phaseMul_eq_phaseMul_iff
public import Theorems.hex_7a.hex_21.Thm_Lean4LPD_PauliString_phaseMul_eq_self_iff
public import Theorems.hex_29.hex_7a.Thm_Lean4LPD_PauliString_phaseMul_phase
public import Theorems.hex_95.hex_9e.Thm_Lean4LPD_PauliString_phaseMul_x
public import Theorems.hex_30.hex_cb.Thm_Lean4LPD_PauliString_phaseMul_z
public import Theorems.hex_f8.hex_2b.Thm_Lean4LPD_PauliString_phaseMul_zero
public import Theorems.hex_02.hex_e5.Thm_Lean4LPD_PauliString_site_mul
public import Theorems.hex_48.hex_bd.Thm_Lean4LPD_PauliString_site_one
public import Theorems.hex_d3.hex_2c.Thm_Lean4LPD_PauliString_site_phaseMul
public import Theorems.hex_e7.hex_17.Thm_Lean4LPD_PauliString_sympForm_mul_self_right
public import Theorems.hex_00.hex_49.Thm_Lean4LPD_PauliString_sympForm_phaseMul_left
public import Theorems.hex_00.hex_88.Thm_Lean4LPD_PauliString_sympForm_phaseMul_right
public import Theorems.hex_5b.hex_6a.Thm_Lean4LPD_PauliString_sympForm_self
public import Theorems.hex_61.hex_73.Thm_Lean4LPD_PauliString_weight_one
public import Theorems.hex_b0.hex_04.Thm_Lean4LPD_PauliString_weight_phaseMul
attribute [local simp] Lean4LPD.PauliString.mem_antiSites
attribute [local simp] Lean4LPD.PauliString.mem_support
attribute [local simp] Lean4LPD.PauliString.phaseMul_eq_phaseMul_iff
attribute [local simp] Lean4LPD.PauliString.phaseMul_eq_self_iff
attribute [local simp] Lean4LPD.PauliString.phaseMul_phase
attribute [local simp] Lean4LPD.PauliString.phaseMul_x
attribute [local simp] Lean4LPD.PauliString.phaseMul_z
attribute [local simp] Lean4LPD.PauliString.phaseMul_zero
attribute [local simp] Lean4LPD.PauliString.site_mul
attribute [local simp] Lean4LPD.PauliString.site_one
attribute [local simp] Lean4LPD.PauliString.site_phaseMul
attribute [local simp] Lean4LPD.PauliString.sympForm_mul_self_right
attribute [local simp] Lean4LPD.PauliString.sympForm_phaseMul_left
attribute [local simp] Lean4LPD.PauliString.sympForm_phaseMul_right
attribute [local simp] Lean4LPD.PauliString.sympForm_self
attribute [local simp] Lean4LPD.PauliString.weight_one
attribute [local simp] Lean4LPD.PauliString.weight_phaseMul


attribute [local simp] Lean4LPD.PauliString.support_phaseMul
attribute [local simp] Lean4LPD.PauliString.self_mem_branch
attribute [local simp] Lean4LPD.PauliString.oneLayer_nil
attribute [local simp] Lean4LPD.PauliString.oneLayer_cons
attribute [local simp] Lean4LPD.PauliString.reachable_nil
attribute [local simp] Lean4LPD.PauliString.reachable_cons
attribute [local simp] Lean4LPD.PauliString.cover_nil

set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD
open Lean4LPD.PauliString
variable {n kh : ℕ} {G H p q : PauliString n} {L : List (PauliString n)} {S T : Finset (Fin n)}
namespace Lean4LPD.PauliString
theorem _root_.solution : ∀ {Ls : List (List (PauliString n))},
    (∀ L ∈ Ls, IsLayer kh L) → 1 ≤ kh →
    ∀ {p q : PauliString n}, q ∈ reachable Ls p → weight q ≤ kh ^ Ls.length * weight p := by
  intro Ls
  induction Ls with
  | nil =>
    intro _ _ p q hq
    rw [reachable_nil, Finset.mem_singleton] at hq
    subst hq
    simp
  | cons L Ls ih =>
    intro hLs hkh p q hq
    rw [reachable_cons, Finset.mem_biUnion] at hq
    obtain ⟨p', hp', hq'⟩ := hq
    have hstep : weight p' ≤ kh * weight p :=
      layer_weight_le (hLs L List.mem_cons_self) hkh hp'
    have hrest : weight q ≤ kh ^ Ls.length * weight p' :=
      ih (fun M hM => hLs M (List.mem_cons_of_mem _ hM)) hkh hq'
    calc weight q ≤ kh ^ Ls.length * weight p' := hrest
      _ ≤ kh ^ Ls.length * (kh * weight p) := Nat.mul_le_mul_left _ hstep
      _ = kh ^ (L :: Ls).length * weight p := by
          rw [List.length_cons, pow_succ]; ring
end Lean4LPD.PauliString
