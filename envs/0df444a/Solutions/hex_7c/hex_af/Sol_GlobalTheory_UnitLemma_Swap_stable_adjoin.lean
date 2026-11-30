-- Prove2me | solution 1 for GlobalTheory.UnitLemma.Swap.stable_adjoin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:52:14.03038+00:00
-- url     : https://prove2.me/submissions/2b76fba9-7320-4221-96db-64f928d2dbaa

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_e7.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ValIrreducible
import Definitions.hex_e6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalRingOfIdem
import Definitions.hex_14.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DualLattice
import Definitions.hex_21.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightedCountStableLatticesProductDescentGLStatement
import Definitions.hex_11.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountAndGramDetSignNormClassStatement
import Definitions.hex_5a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaGramDetEqOneOfSelfDualLatticeStatement
import Definitions.hex_a3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgebraProductIdentity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Swap
open GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Orbit Polynomial
variable {O : Type} [CommRing O] {A A' : Type} [CommRing A] [Algebra O A] [CommRing A'] [Algebra O A']
namespace GlobalTheory.UnitLemma.Swap
theorem _root_.solution (φ : A →ₐ[O] A') (g : A) (M : Submodule O A') (hM : ∀ y ∈ M, φ g * y ∈ M) {a : A}
    (ha : a ∈ Algebra.adjoin O ({g} : Set A)) : ∀ y ∈ M, φ a * y ∈ M := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact hM
  | algebraMap r =>
    intro y hy
    rw [AlgHom.commutes, ← Algebra.smul_def]
    exact M.smul_mem r hy
  | add x z _ _ hx hz =>
    intro y hy
    rw [map_add, add_mul]
    exact M.add_mem (hx y hy) (hz y hy)
  | mul x z _ _ hx hz =>
    intro y hy
    rw [map_mul, mul_assoc]
    exact hx _ (hz y hy)
end GlobalTheory.UnitLemma.Swap
