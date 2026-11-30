-- Prove2me | solution 1 for GlobalTheory.ChooseForms.single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:17:56.917221+00:00
-- url     : https://prove2.me/submissions/75d75757-adb2-4833-9129-2e9b3a1e0401

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_d5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlternatingFormLeftCorankLeOneStatement
import Definitions.hex_11.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemilinearCoefficientMapCocycles
import Definitions.hex_89.hex_8b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_CyclotomicOrders_ExistsCycZPowNeOne
import Definitions.hex_05.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsElementsSelmerFormsSmallCorank
import Theorems.hex_d7.hex_f8.Thm_GlobalTheory_ChooseForms_isCj_iff
import Theorems.hex_93.hex_93.Thm_GlobalTheory_ChooseForms_single_field
import Theorems.hex_be.hex_0b.Thm_GlobalTheory_ChooseForms_body_transfer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel
open GlobalTheory GlobalTheory.ChooseForms
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} (bkP : BKPh X)
  (i : X.Tw) (s : X.Sig i)
open GlobalTheory.TwistDet
namespace GlobalTheory.ChooseForms
theorem _root_.solution (hsd : SelfDual i s) (h1 : SpanOdd i s) (h2 : SpanTwo i s) (h3 : EqDim bkP i s) :
    ∃ R₀ : ℕ, ∀ z, IsTameInertiaElementAtTwistPrime X i z → ∀ L, Small i s L z → ∃ (h : Fin R₀ → GE N) (U : Subgroup (GE N)), (∀ a, h a ∈ L) ∧
      IsOpen (U : Set (GE N)) ∧ U.Normal ∧ ∀ (R : ℕ) (φ φ' : Fin R → GE N), (∀ b, IsCj X (φ b) (φ' b)) →
        (∀ a, ∃ b g, g * φ b * g⁻¹ * (h a)⁻¹ ∈ U) → Corank bkP i s φ φ' (if nu X i = 0 then 0 else 1) := by
  by_cases hρ : ∃ ρ, IsDual i s ρ
  · obtain ⟨ρ, hρ⟩ := hρ
    letI : TopologicalSpace (IsLocalRing.ResidueField (X.O0 i)) := ⊥
    haveI : DiscreteTopology (IsLocalRing.ResidueField (X.O0 i)) := ⟨rfl⟩
    obtain ⟨R₀, hR⟩ := single_field bkP i s (IsLocalRing.ResidueField (X.O0 i))
      (fun x hx => (IsLocalRing.residue_eq_zero_iff x).2 hx) hρ hsd h1 h2 h3
    refine ⟨R₀, fun z hz L hL => ?_⟩
    obtain ⟨h, U, a1, a2, a3, a4⟩ := hR z hz L hL
    refine ⟨h, U, a1, a2, a3, fun R φ φ' hc hφ K _ _ _ _ hK hs ρ' hρ' => ?_⟩
    obtain rfl : ρ = ρ' := MonoidHom.ext fun g => Units.ext ((hρ g).trans (hρ' g).symm)
    obtain rfl : φ' = fun b => cConj X (φ b) := funext fun b => isCj_iff.1 (hc b)
    let f : IsLocalRing.ResidueField (X.O0 i) →ₐ[X.O0 i] K :=
      Ideal.Quotient.liftₐ (IsLocalRing.maximalIdeal (X.O0 i)) (Algebra.ofId _ _) hK
    have hf : Function.Bijective f := ⟨f.toRingHom.injective, fun y => by
      obtain ⟨x, rfl⟩ := hs y
      exact ⟨_, f.commutes x⟩⟩
    exact body_transfer bkP (AlgEquiv.ofBijective f hf) (a4 R φ hφ)
  · exact ⟨0, fun z _ L hL => ⟨Fin.elim0, ⊤, fun a => a.elim0, isOpen_univ, inferInstance,
      fun R φ φ' _ _ K _ _ _ _ _ _ ρ h => (hρ ⟨ρ, h⟩).elim⟩⟩
end GlobalTheory.ChooseForms
