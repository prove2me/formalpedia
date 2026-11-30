-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.GR.ROm.sq_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:26:46.704443+00:00
-- url     : https://prove2.me/submissions/9ae37102-7787-4079-aa07-8ffbb5f312dd

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_d9.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FrobeniusChainCarry
import Definitions.hex_70.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterOrderGenerates
import Definitions.hex_cc.hex_42.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderFundamentalCharacter
import Definitions.hex_c2.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CharacterIdealPrincipalEigen
import Definitions.hex_f3.hex_46.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FundamentalCharacterIdealPowers
import Definitions.hex_1f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FundamentalIdealFrobeniusPowersStatement
import Definitions.hex_36.hex_39.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FundamentalIdealFrobeniusProduct
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.GR.ROm
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C] {v : Valuation C NNReal}
  {F : Type} [Field F]
namespace GlobalTheory.CompanionTheory.Ar.GR.ROm
theorem _root_.solution (hv : v.Integers R) {X : Type} (s : Set (X → C)) (l : (X → C) →ₗ[R] C)
    (b : NNReal) (h : ∀ g ∈ s, ∀ g' ∈ s, v (l (g * g')) ≤ b) :
    ∀ g ∈ sqIdeal (Submodule.span R s), v (l g) ≤ b := by
  let T : Submodule R C :=
    { carrier := {x | v x ≤ b}
      add_mem' := fun hx hy => v.map_add_le hx hy
      zero_mem' := by simp
      smul_mem' := fun r x hx => by
        change v (r • x) ≤ b
        rw [Algebra.smul_def, map_mul]
        exact (mul_le_of_le_one_left' (hv.map_le_one r)).trans hx }
  have : sqIdeal (Submodule.span R s) ≤ T.comap l := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨g, hg, g', hg', rfl⟩
    have h1 : Submodule.span R s * Submodule.span R s ≤ T.comap l := by
      rw [Submodule.span_mul_span]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨a, ha, a', ha', rfl⟩
      exact h a ha a' ha'
    exact h1 (Submodule.mul_mem_mul hg hg')
  exact fun g hg => this hg
end GlobalTheory.CompanionTheory.Ar.GR.ROm
