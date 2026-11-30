-- Prove2me | solution 1 for GlobalTheory.BlochKatoBaseChange.exists_coordLL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:52:18.20884+00:00
-- url     : https://prove2.me/submissions/bab0f6f7-429b-4e30-a721-59f4db276949

import Mathlib
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LatticeConditions
import Definitions.hex_9c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CrystallineCocycleTransportConjugation
import Definitions.hex_72.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompatibleCoboundaries
import Definitions.hex_ba.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalCoefficientChangeCompareIntegral
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_af.hex_31.Thm_GlobalTheory_TwistedSelmerCompare_exists_coefMap
import Theorems.hex_e5.hex_ff.Thm_GlobalTheory_TwistedSelmerCompare_toLLK_bijective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions
open Formalism.WeaklyAdmissibleFiltrations GlobalTheory.TwistedSelmerCompare
open GlobalTheory GlobalTheory.BlochKatoBaseChange
variable {O₀ O : Type} [CommRing O₀] [IsDomain O₀] [CommRing O] [IsDomain O]
  {f : O₀ →+* O} {hf : Function.Injective f} (p : FractionRing O →+ FractionRing O₀)
  (hp : ∀ y x, p (fracMap f hf y * x) = y * p x)
  (hi : ∀ c : O, ∃ d : O₀, p (algebraMap O _ c) = algebraMap O₀ _ d)
variable {l : ℕ} [Fact l.Prime] {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] {Gw : Subgroup (Ω ≃ₐ[E] Ω)}
  [Algebra ℤ_[l] O₀] [TopologicalSpace O₀] [Algebra ℤ_[l] O] [TopologicalSpace O]
  (B₀ : LocBridge l E Ω Gw O₀) (B : LocBridge l E Ω Gw O)
include hp
namespace GlobalTheory.BlochKatoBaseChange
theorem _root_.solution (hz : ∀ z : ℤ_[l], f (algebraMap ℤ_[l] O₀ z) = algebraMap ℤ_[l] O z) :
    ∃ q : ↥B.LL.1 →ₗ[ℚ_[l]] ↥B₀.LL.1, ∀ x, q (Br.toLLK B x) = Br.toLLK B₀ (p x) := by
  obtain ⟨φ, hφ⟩ := exists_coefMap B₀ B f hf hz
  let e := RingEquiv.ofBijective _ (toLLK_bijective B)
  let q : ↥B.LL.1 →+ ↥B₀.LL.1 := (Br.toLLK B₀).toAddMonoidHom.comp (p.comp e.symm.toAddMonoidHom)
  have hq : ∀ x, q (Br.toLLK B x) = Br.toLLK B₀ (p x) := fun x =>
    congrArg (fun y => Br.toLLK B₀ (p y)) (e.symm_apply_apply x)
  refine ⟨{ q with map_smul' := fun r x => ?_ }, hq⟩
  obtain ⟨x, rfl⟩ := (toLLK_bijective B).2 x
  obtain ⟨y, hy⟩ := (toLLK_bijective B₀).2 (algebraMap ℚ_[l] _ r)
  change q (r • Br.toLLK B x) = r • q (Br.toLLK B x)
  rw [Algebra.smul_def, Algebra.smul_def, ← φ.commutes, ← hy, hφ, ← map_mul, hq, hq, hp, map_mul]
end GlobalTheory.BlochKatoBaseChange
