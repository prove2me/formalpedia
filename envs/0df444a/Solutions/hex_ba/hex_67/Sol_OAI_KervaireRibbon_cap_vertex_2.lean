-- Prove2me | solution 2 for OAI.KervaireRibbon.cap_vertex
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-18T22:01:55.26027+00:00
-- url     : https://prove2.me/submissions/f5c30aa8-444b-40ce-8226-536713c5809c

-- Generated from openai/math@1581d4c lean/OAI/GroupTheory/Kervaire/RelatorRigidity.lean:L53-L75
-- (upload_full_project.md Phase 4): solution for node OAI.KervaireRibbon.cap_vertex. The node keeps its source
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

omit [Fintype D] in
lemma cap_vertex (σ : Perm D) {x y : D} (hxy : x ≠ y) (hs : σ x = y) (hz : σ y ≠ x) :
    erase (erase σ x) y = swap x y * (swap x (σ y) * σ) := by
  have hzy : σ y ≠ y := fun h ↦ hxy (σ.injective (hs.trans h.symm))
  unfold erase
  rw [hs]
  change swap y (swap x y (σ y)) * (swap x y * σ) = _
  rw [swap_apply_of_ne_of_ne hz hzy]
  have hg : swap y (σ y) * swap x y = swap x y * swap x (σ y) := by
    ext d
    by_cases hd : d = x
    · subst d
      simp only [mul_apply,swap_apply_left,swap_apply_of_ne_of_ne hz hzy]
    by_cases hd' : d = y
    · subst d
      simp only [mul_apply,swap_apply_right,swap_apply_of_ne_of_ne hxy hz.symm,
        swap_apply_of_ne_of_ne hxy.symm hzy.symm]
    by_cases hd'' : d = σ y
    · subst d
      simp only [mul_apply,swap_apply_of_ne_of_ne hz hzy,swap_apply_right,swap_apply_left]
    · simp only [mul_apply,swap_apply_of_ne_of_ne hd hd',swap_apply_of_ne_of_ne hd' hd'',
        swap_apply_of_ne_of_ne hd hd'']
  rw [← mul_assoc,hg,mul_assoc]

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

end KervaireRibbon

end

end OAI

-- ---- platform node ----
open OAI OAI.KervaireRibbon
open Equiv Equiv.Perm
open scoped Classical


theorem solution : type_of% @_root_.OAI.KervaireRibbon.cap_vertex := @_root_.OAI.KervaireRibbon.cap_vertex
