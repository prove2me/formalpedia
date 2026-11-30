-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.PtDx.mem_xId
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:49:22.113815+00:00
-- url     : https://prove2.me/submissions/b8b7cd84-5bc9-47c4-a067-a4b3c9dfe3e1

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_1f.hex_6d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemFlagSubIff
import Definitions.hex_a9.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemFirstLatticeIff
import Theorems.hex_26.hex_1c.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtDx_mem_vanSub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PtDx
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.GR ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up
variable {o C : Type} [CommRing o] [Field C] [Algebra o C] (RC : Subalgebra o C)
  {F : Type} [Field F] {n : ℕ}
variable {Sg : Type} {r s : Sg → ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Num.PtDx
theorem _root_.solution (D : LieLatticeData C F n Sg r s) (χ : F → C) (i : Fin n) (c : C) :
    c ∈ D.xId χ i ↔ ∃ g ∈ D.M, ∀ x : Fin n → F, (∀ j : Fin n, (i : ℕ) + 1 ≤ (j : ℕ) → x j = 0) →
      g x = c * χ (x i) := by
  unfold LieLatticeData.xId
  rw [AddSubgroup.mem_comap]
  simp only [LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply]
  rw [AddSubgroup.mem_sup]
  constructor
  · rintro ⟨g, hg, z, hz, e⟩
    refine ⟨g, hg, fun x hx => ?_⟩
    have h0 := (mem_vanSub _ z).1 hz x hx
    have := congrFun e x
    simpa [h0] using this
  · rintro ⟨g, hg, h⟩
    refine ⟨g, hg, (c • fun x => χ (x i)) - g, ?_, by abel⟩
    refine (mem_vanSub _ _).2 fun x hx => ?_
    simp [h x hx]
end GlobalTheory.CompanionTheory.Ar.Num.PtDx
