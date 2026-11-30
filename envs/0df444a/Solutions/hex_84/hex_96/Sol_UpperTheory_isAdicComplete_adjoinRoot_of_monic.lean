-- Prove2me | solution 1 for UpperTheory.isAdicComplete_adjoinRoot_of_monic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:38:18.653989+00:00
-- url     : https://prove2.me/submissions/cd6f2e06-7339-4a95-8c08-366adca2a769

import Mathlib
import Definitions.hex_02.hex_58.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_CompleteIntegralClosure
import Definitions.hex_d1.hex_0d.Def_Development_AutomorphicArithmetic_FrobeniusTwistedNorms_IsAdicCompleteAdjoinRootOfMonic
import Theorems.hex_b7.hex_99.Thm_GroundTheory_Arith_Abelian_isPrecomplete_of_basis
import Theorems.hex_77.hex_d1.Thm_GroundTheory_Arith_Abelian_mem_ideal_smul_top_iff_repr
import Theorems.hex_c1.hex_46.Thm_GroundTheory_Arith_Abelian_mem_ideal_smul_top_self_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
namespace UpperTheory
theorem _root_.solution :
    ∀ (O : Type) [CommRing O] (m : Ideal O) [IsAdicComplete m O] (f : O[X]), f.Monic → IsAdicComplete (m.map (AdjoinRoot.of f)) (AdjoinRoot f) := by
  intro O _ m _ f hf
  let pb := AdjoinRoot.powerBasis' hf
  have key : ∀ (n : ℕ) (x : AdjoinRoot f),
      x ∈ ((m.map (AdjoinRoot.of f)) ^ n • (⊤ : Submodule (AdjoinRoot f) (AdjoinRoot f))) ↔
        x ∈ (m ^ n • (⊤ : Submodule O (AdjoinRoot f))) := by
    intro n x
    rw [GroundTheory.Arith.Abelian.mem_ideal_smul_top_self_iff, ← Ideal.map_pow, Ideal.smul_top_eq_map,
      Submodule.restrictScalars_mem, AdjoinRoot.algebraMap_eq]
  have hs : ∀ n (x y : AdjoinRoot f),
      x ≡ y [SMOD ((m.map (AdjoinRoot.of f)) ^ n • (⊤ : Submodule (AdjoinRoot f) (AdjoinRoot f)))] ↔
        x ≡ y [SMOD (m ^ n • (⊤ : Submodule O (AdjoinRoot f)))] := by
    intro n x y
    rw [SModEq.sub_mem, SModEq.sub_mem, key]
  have hH : ∀ x : AdjoinRoot f, (∀ n : ℕ, x ∈ (m ^ n • (⊤ : Submodule O (AdjoinRoot f)))) → x = 0 := by
    intro x hx
    apply pb.basis.repr.injective
    ext i
    rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    refine IsHausdorff.haus' (I := m) _ (fun n => SModEq.zero.2 ?_)
    rw [GroundTheory.Arith.Abelian.mem_ideal_smul_top_self_iff]
    exact (GroundTheory.Arith.Abelian.mem_ideal_smul_top_iff_repr pb.basis (m ^ n) x).1 (hx n) i
  have hP : IsPrecomplete m (AdjoinRoot f) := GroundTheory.Arith.Abelian.isPrecomplete_of_basis m pb.basis
  haveI : IsHausdorff (m.map (AdjoinRoot.of f)) (AdjoinRoot f) :=
    ⟨fun x hx => hH x (fun n => SModEq.zero.1 ((hs n x 0).1 (hx n)))⟩
  haveI : IsPrecomplete (m.map (AdjoinRoot.of f)) (AdjoinRoot f) := by
    refine ⟨fun g hg => ?_⟩
    obtain ⟨L, hL⟩ := hP.prec' g (fun hmn => (hs _ _ _).1 (hg hmn))
    exact ⟨L, fun n => (hs n _ _).2 (hL n)⟩
  exact IsAdicComplete.mk
end UpperTheory
