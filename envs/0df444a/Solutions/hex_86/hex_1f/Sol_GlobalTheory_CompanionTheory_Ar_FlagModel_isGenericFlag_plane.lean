-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagModel.isGenericFlag_plane
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:54:49.207281+00:00
-- url     : https://prove2.me/submissions/3f38d0ed-a8d5-47f3-90f4-417b82437476

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_e2.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NotIsGenericFlagSelf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagModel
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {ξ : Spec (CommRingCat.of Ω) ⟶ X} {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.FlagModel
theorem _root_.solution :
    IsGenericFlag (Ω := Ω) (Ω' := RatFunc Ω) (jPlane Ω) (S := Unit) (r := fun _ => 2) (fun _ => ⊤)
      (fun _ => ![![1, RatFunc.X], ![0, 1]]) 1 := by
  have hj : ∀ (v : Fin 2 → Ω) (m : Fin 2), jPlane Ω v m = algebraMap Ω (RatFunc Ω) (v m) :=
    fun _ _ => rfl
  have hU : ∀ (ι : Type) (hι : Unique ι) (x : ι → RatFunc Ω), x default = RatFunc.X →
      AlgebraicIndependent Ω x := by
    intro ι hι x hx
    rw [algebraicIndependent_unique_type_iff, hx]
    exact RatFunc.transcendental_X
  have key : ∀ K : IntermediateField Ω (RatFunc Ω), RatFunc.X ∈ K →
      Module.finrank K (RatFunc Ω) = 1 := by
    intro K hK
    have hK' : K = ⊤ := by
      rw [eq_top_iff, ← RatFunc.adjoin_X]
      exact IntermediateField.adjoin_simple_le_iff.mpr hK
    subst hK'
    exact IntermediateField.finrank_top
  refine ⟨fun _ => ⇑(Pi.basisFun Ω (Fin 2)), fun _ => !![1, 0; RatFunc.X, 1],
    fun _ => ⟨(Pi.basisFun Ω (Fin 2)).linearIndependent, (Pi.basisFun Ω (Fin 2)).span_eq⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, Nat.one_pos, ?_⟩
  · intro a e
    ext m
    simp [hj, map_mul]
  · intro _
    convert (Pi.basisFun (RatFunc Ω) (Fin 2)).linearIndependent using 1
    all_goals first
      | rfl
      | (ext k m
         fin_cases k <;> fin_cases m <;> simp [hj])
  · intro _
    refine LinearIndependent.pair_iff.mpr fun s t h => ?_
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    subst h0
    simpa using h1
  · intro _ k
    fin_cases k <;> simp
  · intro _ l k h
    fin_cases l <;> fin_cases k <;> simp at h ⊢
  · intro _ i
    congr 1
    ext k m
    fin_cases k <;> fin_cases m <;> simp [hj, Fin.sum_univ_two, Finset.sum_apply]
  · refine hU _ ?_ _ ?_
    · refine ⟨⟨⟨(), ⟨(1, 0), by decide⟩⟩⟩, ?_⟩
      rintro ⟨⟨⟩, ⟨⟨l, k⟩, h⟩⟩
      fin_cases l <;> fin_cases k <;> first | rfl | exact absurd h (by decide)
    · rfl
  · exact key _ (IntermediateField.subset_adjoin _ _ ⟨⟨(), (1, 0)⟩, by simp⟩)
end GlobalTheory.CompanionTheory.Ar.FlagModel
