-- Prove2me | solution 1 for GlobalTheory.Diag.isLieBasis_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:07:05.627501+00:00
-- url     : https://prove2.me/submissions/3258a25e-20dd-489a-92d5-6adaa56e8ed4

import Mathlib
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Theorems.hex_a4.hex_9b.Thm_GlobalTheory_Diag_lieVec_injective
import Theorems.hex_49.hex_cc.Thm_GlobalTheory_Diag_isLieComb_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Semi.Rosenlicht
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR epsScaleR IsTangent IsLieComb IsLieBasis OAct epsPt
  IsLieEigen LieMult)
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open TrivSqZeroExt (inl inr)
open GlobalTheory GlobalTheory.Diag
variable {R : Type} [CommRing R] {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
namespace GlobalTheory.Diag
theorem _root_.solution {n : ℕ} (c : Fin n → (X →+ R)) :
    IsLieBasis (fun i => lieVec (c i)) ↔
      LinearIndependent R c ∧ ⊤ ≤ Submodule.span R (Set.range c) := by
  have key : IsLieBasis (fun i => lieVec (c i)) ↔ ∀ d : X →+ R, ∃! a : Fin n → R, d = ∑ i, a i • c i := by
    unfold IsLieBasis
    constructor
    · rintro ⟨-, h⟩ d
      obtain ⟨a, ha, hu⟩ := h (lieVec d) (isTangent_lieVec d)
      exact ⟨a, lieVec_injective ((isLieComb_iff a c _).1 ha),
        fun b hb => hu b ((isLieComb_iff b c _).2 (congrArg lieVec hb))⟩
    · intro h
      refine ⟨fun i => isTangent_lieVec _, fun w hw => ?_⟩
      obtain ⟨d, rfl⟩ := (isTangent_iff_exists w).1 hw
      obtain ⟨a, ha, hu⟩ := h d
      exact ⟨a, (isLieComb_iff a c _).2 (congrArg lieVec ha),
        fun b hb => hu b (lieVec_injective ((isLieComb_iff b c _).1 hb))⟩
  rw [key]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro a ha i
      obtain ⟨z, -, hz⟩ := h 0
      have h0 : a = z := hz a ha.symm
      have h1 : (0 : Fin n → R) = z := hz 0 (by simp)
      rw [h0, ← h1]
      rfl
    · rintro d -
      obtain ⟨a, ha, -⟩ := h d
      rw [ha]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro ⟨hli, hsp⟩ d
    have hd : d ∈ Submodule.span R (Set.range c) := hsp Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hd
    obtain ⟨a, ha⟩ := hd
    refine ⟨a, ha.symm, fun b hb => ?_⟩
    have h0 := Fintype.linearIndependent_iff.1 hli (b - a)
      (by simp [sub_smul, Finset.sum_sub_distrib, ← hb, ha])
    funext i
    simpa [sub_eq_zero] using h0 i
end GlobalTheory.Diag
