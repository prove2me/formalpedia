-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NormOnto.field_norm_onto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:21:15.207859+00:00
-- url     : https://prove2.me/submissions/0f5c04c8-aa0a-4a1c-b6a9-bdd6bcd3a051

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_0a.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapFirstProperty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormOnto
namespace GlobalTheory.CompanionTheory.NormOnto
theorem _root_.solution {L : Type*} [Field L] [Finite L] (ρ : RingAut L) (e : ℕ) (he : 0 < e)
    (h1 : ρ ^ e = 1) (hne : ∀ j, 0 < j → j < e → ρ ^ j ≠ 1) (a : L) (ha0 : a ≠ 0) (hfix : ρ a = a) :
    ∃ w : L, w ≠ 0 ∧ ∏ j ∈ range e, (ρ ^ j) w = a := by
  have hord : orderOf ρ = e := by
    rw [orderOf_eq_iff he]
    exact ⟨h1, fun m hm hm0 => hne m hm0 hm⟩
  have hfin : IsOfFinOrder ρ := isOfFinOrder_iff_pow_eq_one.2 ⟨e, he, h1⟩
  let G := Subgroup.zpowers ρ
  haveI : Finite G := Finite.of_equiv _ (finEquivZPowers hfin)
  haveI := Fintype.ofFinite G
  let K := FixedPoints.subfield G L
  have haK : a ∈ K := by
    intro g
    have hle : G ≤ MulAction.stabilizer (RingAut L) a := by
      rw [Subgroup.zpowers_le]
      exact hfix
    exact hle g.2
  let aK : K := ⟨a, haK⟩
  have haK0 : aK ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
  obtain ⟨v, hv⟩ := FiniteField.unitsMap_norm_surjective K L (Units.mk0 aK haK0)
  have hv' : Algebra.norm K (v : L) = aK := by
    have := congrArg Units.val hv
    simpa using this
  refine ⟨v, v.ne_zero, ?_⟩
  have h2 := Algebra.norm_eq_prod_automorphisms K (v : L)
  rw [hv'] at h2
  have h3 : (∏ σ : L ≃ₐ[K] L, σ (v : L)) = ∏ g : G, (g : RingAut L) (v : L) := by
    symm
    exact Fintype.prod_equiv (FixedPoints.toAlgAutMulEquiv G L) _ _ (fun g => rfl)
  have h4 : (∏ g : G, (g : RingAut L) (v : L)) = ∏ i : Fin (orderOf ρ), (ρ ^ (i : ℕ)) (v : L) := by
    symm
    exact Fintype.prod_equiv (finEquivZPowers hfin) _ _ (fun i => by simp [finEquivZPowers_apply])
  rw [h3, h4, Fin.prod_univ_eq_prod_range (fun i => (ρ ^ i) (v : L)), hord] at h2
  exact h2.symm
end GlobalTheory.CompanionTheory.NormOnto
