-- Prove2me | solution 2 for OAI.KervaireRibbon.dart_pinch
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-18T22:18:36.221304+00:00
-- url     : https://prove2.me/submissions/1f75caac-63a6-4a83-a95e-f5c2b6aaf504

-- Generated from openai/math@1581d4c lean/OAI/GroupTheory/Kervaire/Circles.lean:L119-L159
-- (upload_full_project.md Phase 4): solution for node OAI.KervaireRibbon.dart_pinch. The node keeps its source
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

-- ---- from OAI.GroupTheory.Kervaire.Circles ----
-- Lean 4.33.1 equivalents of the upstream Lean 4.34 theorem names.
namespace OAI

noncomputable section

namespace KervaireRibbon

section
open Equiv Equiv.Perm
open scoped Classical
variable {D : Type*} [DecidableEq D] [Finite D]

end
open Monoid Multiplicative
open scoped Classical
variable {D A : Type*} [Group A]
/-- An actual adjacent cancellable unit pair in a coefficient-valued outside
word. Nothing about coefficients being finite or torsion-free is used. -/
lemma dart_pinch (t : D → ℤ) (c : D → A) (l : List D) (hl : l ≠ [])
    (ht : ∀ d ∈ l, t d = 1 ∨ t d = -1) (g : A)
    (he : dartEval t c l = Coprod.inl g) :
    ∃ pre post x y, l = pre ++ x::y::post ∧ c x = 1 ∧ t y = -t x := by
  let U : D → ℤˣ := fun d ↦ if t d = 1 then 1 else -1
  have hU (d) (hd : d ∈ l) : ((U d : ℤˣ) : ℤ) = t d := by
    rcases ht d hd with h | h <;> simp [U,h]
  have hn : ¬ l.IsChain (fun x y ↦ c x = 1 → t x = t y) := by
    intro hc
    let L := l.map (fun d ↦ (U d,c d))
    have hLc : L.IsChain (fun x y : ℤˣ × A ↦ x.2 = 1 → x.1 = y.1) := by
      change (l.map _).IsChain _
      rw [List.isChain_map]
      exact hc.imp (fun x y hh hh' ↦ by simp only [U,hh hh'])
    let w : HNNExtension.NormalWord.ReducedWord A ⊥ ⊥ :=
      ⟨1,L,by simpa only [HNNExtension.toSubgroup,ite_self,Subgroup.mem_bot] using hLc⟩
    have hL : L = [] := by
      apply HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range w
        (φ := MulEquiv.refl (⊥ : Subgroup A))
      refine ⟨g,?_⟩
      let q : FreeProd A →* HNNExtension A ⊥ ⊥ (MulEquiv.refl (⊥ : Subgroup A)) :=
        Coprod.lift HNNExtension.of (zpowersHom _ HNNExtension.t)
      have hh := congrArg q he
      have hmap : (l.map (fun d ↦ HNNExtension.t ^ (U d : ℤ) * HNNExtension.of (c d))) =
          (l.map (fun d ↦ q (dartLetter t c d))) := by
        apply List.map_congr_left
        intro d hd
        simp [q,dartLetter,hU d hd]
      have hh' := hh.symm
      rw [show q (Coprod.inl g) = HNNExtension.of g by simp [q],dartEval,map_list_prod,List.map_map,Function.comp_def,← hmap] at hh'
      simpa [HNNExtension.NormalWord.ReducedWord.prod,w,L,Function.comp_def] using hh'
    exact hl (List.map_eq_nil_iff.mp hL)
  rw [List.isChain_iff_forall_rel_of_append_cons_cons] at hn
  push Not at hn
  obtain ⟨x,y,pre,post,hl',hc,hne⟩ := hn
  have hx : x ∈ l := by rw [hl']; simp
  have hy : y ∈ l := by rw [hl']; simp
  refine ⟨pre,post,x,y,hl',hc,?_⟩
  rcases ht x hx with ha | ha <;> rcases ht y hy with hb | hb <;> omega
end KervaireRibbon

end

end OAI

-- ---- platform node ----
open OAI OAI.KervaireRibbon
open Monoid Multiplicative
open scoped Classical


theorem solution : type_of% @_root_.OAI.KervaireRibbon.dart_pinch := @_root_.OAI.KervaireRibbon.dart_pinch
