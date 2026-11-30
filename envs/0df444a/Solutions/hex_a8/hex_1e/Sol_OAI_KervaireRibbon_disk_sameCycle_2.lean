-- Prove2me | solution 2 for OAI.KervaireRibbon.disk_sameCycle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-18T22:09:24.987982+00:00
-- url     : https://prove2.me/submissions/2f267066-eca5-4072-9f77-6d6c32756d33

-- Generated from openai/math@1581d4c lean/OAI/GroupTheory/Kervaire/RelatorRigidity.lean:L360-L388
-- (upload_full_project.md Phase 4): solution for node OAI.KervaireRibbon.disk_sameCycle. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_99.hex_e0.Def_Kervaire
import Definitions.hex_0f.hex_79.Def_OAI_GroupTheory_Kervaire_Reductions
import Definitions.hex_ba.hex_3e.Def_OAI_GroupTheory_Kervaire_PermutationCycles
import Definitions.hex_f1.hex_d5.Def_OAI_GroupTheory_Kervaire_Components
import Definitions.hex_ae.hex_92.Def_OAI_GroupTheory_Kervaire_Suppression
import Definitions.hex_9c.hex_f3.Def_OAI_GroupTheory_Kervaire_ComponentFibers
import Definitions.hex_37.hex_a0.Def_OAI_GroupTheory_Kervaire_StrongLimits
import Definitions.hex_a0.hex_98.Def_OAI_GroupTheory_Kervaire_SpectralMeasures
import Definitions.hex_ea.hex_34.Def_OAI_GroupTheory_Kervaire_SpectralLogarithm
import Definitions.hex_40.hex_aa.Def_OAI_GroupTheory_Kervaire_ScalarPhase
import Definitions.hex_83.hex_eb.Def_OAI_GroupTheory_Kervaire_TraceCalculus
import Definitions.hex_a5.hex_bd.Def_OAI_GroupTheory_Kervaire_SpectralApproximation
import Definitions.hex_e8.hex_5f.Def_OAI_GroupTheory_Kervaire_PhaseSubadditivity
import Definitions.hex_f8.hex_a0.Def_OAI_GroupTheory_Kervaire_PhaseNaturality
import Definitions.hex_3f.hex_e9.Def_OAI_GroupTheory_Kervaire_PhaseGrids
import Definitions.hex_89.hex_08.Def_OAI_GroupTheory_Kervaire_RegularOperators
import Definitions.hex_91.hex_da.Def_OAI_GroupTheory_Kervaire_MatrixTrace
import Definitions.hex_7b.hex_3a.Def_OAI_GroupTheory_Kervaire_MatrixShifts
import Definitions.hex_c0.hex_74.Def_OAI_GroupTheory_Kervaire_WeightedCycles
import Definitions.hex_51.hex_e5.Def_OAI_GroupTheory_Kervaire_PhaseFaithfulness
import Definitions.hex_16.hex_e5.Def_OAI_GroupTheory_Kervaire_PhaseDimension
import Definitions.hex_2e.hex_80.Def_OAI_GroupTheory_Kervaire_MixingOperators
import Definitions.hex_2b.hex_d8.Def_OAI_GroupTheory_Kervaire_HaarCurrents
import Definitions.hex_1a.hex_d8.Def_OAI_GroupTheory_Kervaire_CurrentPullback
import Definitions.hex_9d.hex_75.Def_OAI_GroupTheory_Kervaire_IncidenceSpaces
import Definitions.hex_d1.hex_23.Def_OAI_GroupTheory_Kervaire_IncidenceTangent
import Definitions.hex_c5.hex_1a.Def_OAI_GroupTheory_Kervaire_UnitaryHomotopy
import Definitions.hex_b3.hex_c0.Def_OAI_GroupTheory_Kervaire_IncidenceDegree
import Definitions.hex_d7.hex_21.Def_OAI_GroupTheory_Kervaire_CurrentExistence
import Definitions.hex_58.hex_ef.Def_OAI_GroupTheory_Kervaire_SignedIncidence
import Definitions.hex_ce.hex_1b.Def_OAI_GroupTheory_Kervaire_FixedSpaces
import Definitions.hex_09.hex_72.Def_OAI_GroupTheory_Kervaire_Traversal
import Definitions.hex_07.hex_1b.Def_OAI_GroupTheory_Kervaire_BoundaryFlow
import Definitions.hex_42.hex_99.Def_OAI_GroupTheory_Kervaire_RelatorRigidity

-- ---- from OAI.GroupTheory.Kervaire.RelatorRigidity ----
-- Lean 4.33.1 equivalents of the upstream Lean 4.34 theorem names.
namespace OAI

noncomputable section

namespace KervaireRibbon

section
open Equiv Equiv.Perm
open scoped Classical
variable {D A : Type*} [Fintype D] [DecidableEq D] [Group A]

end

section
open Equiv Equiv.Perm
open scoped Classical
variable {D B : Type*} [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]

end

section
open Equiv Equiv.Perm
open scoped Classical
variable {V I D : Type*} [Fintype V] [Fintype I] [Fintype D]

end

open Equiv Equiv.Perm
open scoped Classical
variable {V I D A : Type*} [Fintype V] [Fintype I] [Fintype D] [DecidableEq D] [Group A]

omit [Fintype V] [Fintype D] [DecidableEq D] [Group A] in
/-- Every dart on a word disk lies in the same ribbon component as its
chosen representative. -/
lemma disk_sameCycle (ρ : Perm I) (hρ : ∀ i j, ρ.SameCycle i j)
    (a : I → A) (s : I → ℤ) (σ : Perm D) (t : D → ℤ)
    (b : DiskAtlas (V := V) ρ a s σ t) (v : V) (i j : I) :
    σ.SameCycle (b.disk (v,i)) (b.disk (v,j)) := by
  let f : I → D := fun i ↦ b.disk (v,i)
  by_cases hv : b.ε v = 1
  · have hf (i) : σ (f i) = f (ρ i) := by simpa only [f,vertexNext,hv,ite_true] using b.next v i
    obtain ⟨n,hn⟩ := (hρ i j).exists_nat_pow_eq
    have hp : ∀ n, (σ^n) (f i) = f ((ρ^n) i) := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ',mul_apply,ih,hf,pow_succ',mul_apply]
    have hh := (hp n).trans (congrArg f hn)
    change σ.SameCycle (f i) (f j)
    rw [← hh]
    exact SameCycle.rfl.pow_right
  · have hf (i) : σ (f i) = f (ρ.symm i) := by simpa only [f,vertexNext,hv,ite_false] using b.next v i
    obtain ⟨n,hn⟩ := (hρ i j).inv.exists_nat_pow_eq
    have hp : ∀ n, (σ^n) (f i) = f ((ρ.symm^n) i) := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ',mul_apply,ih,hf,pow_succ',mul_apply]
    have hh := (hp n).trans (congrArg f hn)
    change σ.SameCycle (f i) (f j)
    rw [← hh]
    exact SameCycle.rfl.pow_right

end KervaireRibbon

end

end OAI

-- ---- platform node ----
open OAI OAI.KervaireRibbon
open Equiv Equiv.Perm
open scoped Classical


theorem solution : type_of% @_root_.OAI.KervaireRibbon.disk_sameCycle := @_root_.OAI.KervaireRibbon.disk_sameCycle
