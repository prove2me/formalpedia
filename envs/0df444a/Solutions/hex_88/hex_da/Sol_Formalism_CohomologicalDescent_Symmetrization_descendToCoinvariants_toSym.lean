-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.descendToCoinvariants_toSym
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:48:33.089178+00:00
-- url     : https://prove2.me/submissions/917742f3-8151-4659-aa07-792062fa8117

import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Finset
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization

namespace Aux
theorem normsym {k R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] [DecidableEq R] [DecidableEq P] [Fintype R]
    [Fintype P] {n : ℕ} (z : Tens R P M n) : NmS k (toSym k z) = ∑ σ : Equiv.Perm (Fin n), perm k σ z := by
  funext g
  rw [Finset.sum_apply]
  have rhs : ∀ σ : Equiv.Perm (Fin n), Formalism.CohomologicalDescent.Symmetrization.perm k σ z g = z (g ∘ σ) := fun _ => rfl
  rw [Finset.sum_congr rfl (fun σ _ => rhs σ)]
  have lhs : NmS k (toSym k z) g = (Formalism.CohomologicalDescent.Symmetrization.mfact (cont g) : k) • ∑ h ∈ Finset.univ.filter (fun h : Fin n → R × P => cont h = cont g), z h := by
    show (Formalism.CohomologicalDescent.Symmetrization.mfact (cont g) : k) • (toSym k z) (cont g) = _
    congr 1
    show (∑ h ∈ Finset.univ.filter (fun h : Fin n → R × P => cont h = cont g), LinearMap.proj (R := k) (φ := fun _ : Fin n → R × P => M) h) z = _
    rw [LinearMap.sum_apply]
    rfl
  rw [lhs]
  have mem : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      g ∘ σ ∈ Finset.univ.filter (fun h : Fin n → R × P => cont h = cont g) := by
    intro σ _
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Subtype.ext ?_⟩
    show Finset.univ.val.map (g ∘ σ) = Finset.univ.val.map g
    rw [← Multiset.map_map]
    congr 1
    exact Multiset.map_univ_val_equiv σ
  rw [← Finset.sum_fiberwise_of_maps_to mem (fun σ => z (g ∘ σ)), Finset.smul_sum]
  refine Finset.sum_congr rfl (fun h hh => ?_)
  have hc : cont h = cont g := (Finset.mem_filter.1 hh).2
  have cnt : ∀ (f : Fin n → R × P) (v : R × P), Fintype.card {a // f a = v} = Multiset.count v (Finset.univ.val.map f) := by
    intro f v
    rw [Fintype.card_subtype, Multiset.count_map]
    simp only [eq_comm]
    rfl
  have fib : ∀ v, Fintype.card {a // h a = v} = Fintype.card {a // g a = v} := by
    intro v
    rw [cnt, cnt]
    exact congrArg (Multiset.count v) (congrArg Subtype.val hc)
  obtain ⟨σ0, hσ0⟩ : ∃ σ0 : Equiv.Perm (Fin n), g ∘ σ0 = h := by
    refine ⟨Equiv.ofFiberEquiv (f := h) (g := g) (fun v => Fintype.equivOfCardEq (fib v)), ?_⟩
    funext a
    exact Equiv.ofFiberEquiv_map _ a
  have card : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => g ∘ σ = h)).card
      = Formalism.CohomologicalDescent.Symmetrization.mfact (cont g) := by
    have e1 : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => g ∘ σ = h)).card
        = Fintype.card {τ : Equiv.Perm (Fin n) // g ∘ τ = g} := by
      rw [← Fintype.card_subtype]
      refine Fintype.card_congr
        { toFun := fun σ => ⟨σ.1 * σ0⁻¹, ?_⟩
          invFun := fun τ => ⟨τ.1 * σ0, ?_⟩
          left_inv := fun σ => Subtype.ext (by simp)
          right_inv := fun τ => Subtype.ext (by simp) }
      · funext a
        show g (σ.1 (σ0.symm a)) = g a
        refine (congrFun σ.2 (σ0.symm a)).trans ?_
        exact (congrFun hσ0 (σ0.symm a)).symm.trans (congrArg g (σ0.apply_symm_apply a))
      · funext a
        show g (τ.1 (σ0 a)) = h a
        exact (congrFun τ.2 (σ0 a)).trans (congrFun hσ0 a)
    rw [e1, DomMulAct.stabilizer_card]
    unfold Formalism.CohomologicalDescent.Symmetrization.mfact
    exact Finset.prod_congr rfl (fun v _ => congrArg Nat.factorial (cnt g v))
  rw [Finset.sum_congr rfl (fun σ hσ => by rw [(Finset.mem_filter.1 hσ).2]), Finset.sum_const, card,
    Nat.cast_smul_eq_nsmul]
end Aux
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {K R P M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M] [DecidableEq R] [DecidableEq P]
  [Fintype R] [Fintype P] {n : ℕ}
theorem _root_.solution (T : Module.End K (Tens R P M n)) (hT : ∀ σ, Commute (perm K σ) T) (z : Tens R P M n) :
    descendToCoinvariants T (toSym K z) = toSym K (T z)  := by
  have inv : ∀ (σ : Equiv.Perm (Fin n)) (y : Tens R P M n), toSym K (perm K σ y) = toSym K y := by
    intro σ y
    funext m
    have key : ∀ w : Tens R P M n, toSym K w m
        = ∑ g ∈ Finset.univ.filter (fun g : Fin n → R × P => cont g = m), w g := by
      intro w
      show (∑ g ∈ Finset.univ.filter (fun g : Fin n → R × P => cont g = m), LinearMap.proj (R := K) (φ := fun _ : Fin n → R × P => M) g) w = _
      rw [LinearMap.sum_apply]; rfl
    rw [key, key]
    have cs : ∀ (g : Fin n → R × P) (τ : Equiv.Perm (Fin n)), cont (g ∘ τ) = cont g := by
      intro g τ
      refine Subtype.ext ?_
      show Finset.univ.val.map (g ∘ τ) = Finset.univ.val.map g
      rw [← Multiset.map_map]
      congr 1
      exact Multiset.map_univ_val_equiv τ
    refine Finset.sum_nbij' (fun g => g ∘ σ) (fun g => g ∘ σ.symm) (fun g hg => ?_) (fun g hg => ?_)
      (fun g _ => ?_) (fun g _ => ?_) (fun g _ => rfl)
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (cs g σ).trans (Finset.mem_filter.1 hg).2⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (cs g σ.symm).trans (Finset.mem_filter.1 hg).2⟩
    · funext a; simp
    · funext a; simp
  have comm : ∀ σ : Equiv.Perm (Fin n), T (perm K σ z) = perm K σ (T z) := fun σ => by
    have := congrArg (fun f : Module.End K (Tens R P M n) => f z) (hT σ).eq
    exact this.symm
  have hf : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  unfold Formalism.CohomologicalDescent.Symmetrization.descendToCoinvariants
  rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, Aux.normsym, map_sum, map_sum]
  rw [Finset.sum_congr rfl (fun σ _ => by rw [comm σ, inv]), Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hf, one_smul]

