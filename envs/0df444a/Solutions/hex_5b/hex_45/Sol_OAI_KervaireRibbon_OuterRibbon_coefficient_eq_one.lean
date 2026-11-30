-- Prove2me | solution 1 for OAI.KervaireRibbon.OuterRibbon.coefficient_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-18T22:28:41.250486+00:00
-- url     : https://prove2.me/submissions/c94569c4-5006-4cd0-96d7-ba32e20fed43

-- Generated from openai/math@1581d4c lean/OAI/GroupTheory/Kervaire/OuterRibbon.lean:L262-L293
-- (upload_full_project.md Phase 4): solution for node OAI.KervaireRibbon.OuterRibbon.coefficient_eq_one. The node keeps its source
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
import Definitions.hex_1d.hex_9a.Def_OAI_GroupTheory_Kervaire_VertexJoin
import Definitions.hex_34.hex_76.Def_OAI_GroupTheory_Kervaire_Circles
import Definitions.hex_4f.hex_79.Def_OAI_GroupTheory_Kervaire_Splicing
import Definitions.hex_15.hex_ff.Def_OAI_GroupTheory_Kervaire_Capping
import Definitions.hex_00.hex_85.Def_OAI_GroupTheory_Kervaire_OuterRibbon
import Theorems.hex_34.hex_86.Thm_OAI_KervaireRibbon_OuterRibbon_cap
import Theorems.hex_4f.hex_ed.Thm_OAI_KervaireRibbon_dart_pinch

-- ---- from OAI.GroupTheory.Kervaire.OuterRibbon ----
-- Lean 4.33.1 equivalents of the upstream Lean 4.34 theorem names.
namespace OAI

noncomputable section

namespace KervaireRibbon

section
open Equiv Equiv.Perm
open scoped Classical
variable {V I D A : Type*} [Fintype V] [Fintype I] [Fintype D] [DecidableEq D] [Group A]

end
section
open Equiv Equiv.Perm
open scoped Classical
variable {V I D A : Type*} [Fintype V] [Fintype I] [Fintype D] [DecidableEq D] [Group A]

end
open Equiv Equiv.Perm Monoid Multiplicative
open scoped Classical
variable {V I D A : Type*} [Fintype V] [Fintype I] [Fintype D] [DecidableEq D] [Group A]

/-- The outside word of a planar relator ribbon can be a coefficient only
when that coefficient is trivial. This is the complete inside-out cap induction. -/
theorem OuterRibbon.coefficient_eq_one [Nonempty I]
    {ρ : Perm I} (hρ : ∀ i j, ρ.SameCycle i j) {a : I → A}
    {s : I → ℤ} (hs : ∀ i, s i = 1 ∨ s i = -1) (hsum : (∑ i, s i) = 1 ∨ (∑ i, s i) = -1)
    {o : D} {l : List D} (r : OuterRibbon (V := V) ρ a s o l) (g : A)
    (he : r.value = Coprod.inl g) : g = 1 := by
  suffices ∀ n (l : List D), l.length = n → ∀ r : OuterRibbon (V := V) ρ a s o l,
      r.value = Coprod.inl g → g=1 by exact this l.length l rfl r he
  intro n
  induction n using Nat.strong_induction_on with | h n ih =>
    intro l hn r he
    by_cases hl : l = []
    · subst l
      have ho : r.σ o = o := by simpa only [Circle,List.nil_append,List.isChain_cons_cons,List.isChain_singleton,and_true] using r.circle
      have hv : r.value = 1 := by
        simp only [OuterRibbon.value,dartEval,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
          dartLetter,corner,r.marker,r.marker_sign,ho,mul_inv_cancel,ofAdd_zero,map_one,mul_one]
      apply (Coprod.inl_injective (N := Multiplicative ℤ))
      simpa only [map_one] using he.symm.trans hv
    · have hd : dartEval r.t (corner r.σ r.θ r.u) l = Coprod.inl ((corner r.σ r.θ r.u o)⁻¹*g) := by
        have hh : Coprod.inl (corner r.σ r.θ r.u o) * dartEval r.t (corner r.σ r.θ r.u) l = Coprod.inl g := by
          simpa only [OuterRibbon.value,dartEval_cons,dartLetter,r.marker_sign,ofAdd_zero,map_one,one_mul] using he
        rw [map_mul,map_inv]
        exact (eq_inv_mul_iff_mul_eq).mpr hh
      obtain ⟨pre,post,x,y,hl',hcx,hpair⟩ := dart_pinch r.t (corner r.σ r.θ r.u) l hl r.unit
        ((corner r.σ r.θ r.u o)⁻¹*g) hd
      subst l
      obtain ⟨r',hr'⟩ := r.cap hρ hs hsum pre post x y hcx hpair
      apply ih (pre++post).length (by simp only [List.length_append,List.length_cons] at hn ⊢; omega)
        (pre++post) rfl r'
      exact hr'.trans he
end KervaireRibbon

end

end OAI

-- ---- platform node ----
open OAI OAI.KervaireRibbon
open Equiv Equiv.Perm Monoid Multiplicative
open scoped Classical


theorem solution : type_of% @_root_.OAI.KervaireRibbon.OuterRibbon.coefficient_eq_one := @_root_.OAI.KervaireRibbon.OuterRibbon.coefficient_eq_one
