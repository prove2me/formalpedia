-- Prove2me | solution 1 for GlobalTheory.ToricRational.atSide_emb_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:41:31.085746+00:00
-- url     : https://prove2.me/submissions/dd4c3bc6-18a9-4716-8a0a-7ab1fafb13c4

import Mathlib
import Definitions.hex_ab.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsValueTiedOfIsToricElt
import Definitions.hex_02.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricSumEqHeckeLValueMulAuxiliaryFactorsStatement
import Definitions.hex_8c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeLNeZeroNat
import Definitions.hex_1e.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCMValueHeckeCharacterAuxiliarySetOfEmpty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions GlobalTheory.CMVal GlobalTheory.HeckeGal GlobalTheory.ToricDenom GlobalTheory.ToricDistribution
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (lamF upIdele)
open GlobalTheory GlobalTheory.ToricRational
attribute [local instance 10000] GlobalTheory.GalChar.isTorsionFree_field
variable {D : D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
theorem solution {i : X.Tw} {ι : ℂ →+* Kbar X i}
    (h : ∀ x : D.LL0, ι (D.what₂.embLL (x : D.what₂.LL)) = toBar X i (X.emb0 i x)) (b : Bool) (σ : D.host.E →+* ℂ) (x : D.host.E) :
    atSide X b ι (σ x) ∈ (algebraMap (FractionRing (X.O i)) (Kbar X i)).range := by
  have : IsGalois ℚ D.host.E := D.host.hostE_isGalois
  have key : ∀ σ : D.host.E →+* ℂ, ι (σ x) ∈ (algebraMap (FractionRing (X.O i)) (Kbar X i)).range := fun σ => by
    let _ : Algebra D.host.E ℂ := D.host.φ₀.toAlgebra
    have : IsScalarTower ℚ D.host.E ℂ := IsScalarTower.of_algebraMap_eq fun q => (map_ratCast D.host.φ₀ q).symm
    have e : D.host.φ₀ (σ.toRatAlgHom.restrictNormal D.host.E x) = σ x := σ.toRatAlgHom.restrictNormal_commutes D.host.E x
    rw [← e, ← D.embE_φ₀]
    exact ⟨_, (h ⟨_, D.hostField_le_fixedField _⟩).symm⟩
  cases b
  · exact key ((starRingEnd ℂ).comp σ)
  · exact key σ
