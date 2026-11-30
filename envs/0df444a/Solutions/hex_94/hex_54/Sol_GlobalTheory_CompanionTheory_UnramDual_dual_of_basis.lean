-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnramDual.dual_of_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:46:37.103801+00:00
-- url     : https://prove2.me/submissions/d3fa5741-ff79-49dc-b64b-f61fa13f9da8

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_3f.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedDualFamilyHolds
import Theorems.hex_18.hex_ab.Thm_GlobalTheory_CompanionTheory_UnramDual_exists_isUnit_sum
import Theorems.hex_71.hex_29.Thm_GlobalTheory_CompanionTheory_UnramDual_isUnit_det
import Theorems.hex_e1.hex_e2.Thm_GlobalTheory_CompanionTheory_UnramDual_ints
import Theorems.hex_07.hex_51.Thm_GlobalTheory_CompanionTheory_UnramDual_algebraMap_le_one
import Theorems.hex_32.hex_94.Thm_GlobalTheory_CompanionTheory_UnramDual_map_le_one_of_basis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnramDual
noncomputable section
open ValuativeRel PositivityTheory.Rg.Tf.Loc
variable {k E : Type} [Field k] [ValuativeRel k] [Field E] [ValuativeRel E] [Algebra k E]
  [ValuativeExtension k E] [FiniteDimensional k E] [IsGalois k E]
namespace GlobalTheory.CompanionTheory.UnramDual
theorem _root_.solution (σ : E ≃ₐ[k] E) (b : Module.Basis (Fin (Module.finrank k E)) k E)
    (hbi : ∀ i, b i ∈ intO E) (hbr : ∀ x : E, x ∈ intO E ↔ ∀ i, b.repr x i ∈ intO k)
    (hres : ∀ j : ℕ, 0 < j → j < Module.finrank k E →
      ∃ x : E, x ∈ intO E ∧ valuation E ((σ ^ j) x - x) = 1) :
    (∃ a : E, a ∈ intO E ∧ ∑ j ∈ Finset.range (Module.finrank k E), (σ ^ j) a = 1) ∧
    ∃ x y : Fin (Module.finrank k E) → E, (∀ i, x i ∈ intO E ∧ y i ∈ intO E) ∧
      ∀ j < Module.finrank k E, ∑ i, x i * (σ ^ j) (y i) = if j = 0 then 1 else 0 := by
  classical
  have hpos : 0 < Module.finrank k E := Module.finrank_pos
  have hσℓ : σ ^ Module.finrank k E = 1 := by
    rw [← IsGalois.card_aut_eq_finrank]; exact pow_card_eq_one'
  have hpres : ∀ (τ : E ≃ₐ[k] E) (x : E), valuation E x ≤ 1 → valuation E (τ x) ≤ 1 :=
    fun τ x hx => map_le_one_of_basis b hbi hbr τ hx
  let e : Fin (Module.finrank k E) → RO E ≃+* RO E :=
    fun j => autRO (σ ^ (j : ℕ)) (hpres _) (hpres _)
  have he : ∀ j (x : RO E), ((e j x : RO E) : E) = (σ ^ (j : ℕ)) x := fun _ _ => rfl
  have hlt : ∀ i j : Fin (Module.finrank k E), i < j → ∃ x, IsUnit (e j x - e i x) := by
    intro i j hij
    have hij' : (i : ℕ) < j := hij
    obtain ⟨y, hy, hy1⟩ := hres ((j : ℕ) - i) (by omega) (by have := j.2; omega)
    refine ⟨⟨(σ ^ (i : ℕ)).symm y, hpres _ _ hy⟩, (ints (E := E)).isUnit_iff_valuation_eq_one.2 ?_⟩
    have hj : σ ^ (j : ℕ) = σ ^ ((j : ℕ) - i) * σ ^ (i : ℕ) := (pow_sub_mul_pow σ hij'.le).symm
    have : algebraMap (RO E) E (e j ⟨(σ ^ (i : ℕ)).symm y, hpres _ _ hy⟩ -
        e i ⟨(σ ^ (i : ℕ)).symm y, hpres _ _ hy⟩) = (σ ^ ((j : ℕ) - i)) y - y := by
      change (σ ^ (j : ℕ)) ((σ ^ (i : ℕ)).symm y) - (σ ^ (i : ℕ)) ((σ ^ (i : ℕ)).symm y) = _
      rw [hj, AlgEquiv.mul_apply, AlgEquiv.apply_symm_apply]
    rw [this]; exact hy1
  have hd : ∀ i j, i ≠ j → ∃ x, IsUnit (e i x - e j x) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · obtain ⟨x, hx⟩ := hlt i j h
      exact ⟨x, by simpa using hx.neg⟩
    · exact hlt j i h
  haveI : Nonempty (Fin (Module.finrank k E)) := ⟨⟨0, hpos⟩⟩
  constructor
  · obtain ⟨x0, hx0⟩ := exists_isUnit_sum e hd
    set c : E := ∑ j ∈ Finset.range (Module.finrank k E), (σ ^ j) (x0 : E) with hc
    have hcv : valuation E c = 1 := by
      have h1 := (ints (E := E)).isUnit_iff_valuation_eq_one.1 hx0
      have h2 : algebraMap (RO E) E (∑ i, e i x0) = c := by
        rw [map_sum, hc, ← Fin.sum_univ_eq_sum_range (fun j => (σ ^ j) (x0 : E))]
        rfl
      rwa [h2] at h1
    have hc0 : c ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hcv]; exact one_ne_zero)
    have hcσ : σ c = c := by
      have h1 : σ c = ∑ j ∈ Finset.range (Module.finrank k E), (σ ^ (j + 1)) (x0 : E) := by
        rw [hc, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ']; rfl
      have h2 := Finset.sum_range_succ (fun j => (σ ^ j) (x0 : E)) (Module.finrank k E)
      rw [Finset.sum_range_succ'] at h2
      rw [h1]
      simp only [hσℓ, pow_zero, AlgEquiv.one_apply] at h2
      exact add_right_cancel h2
    have hcj : ∀ j : ℕ, (σ ^ j) c = c := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, AlgEquiv.mul_apply, hcσ, ih]
    refine ⟨x0 * c⁻¹, ?_, ?_⟩
    · change valuation E (x0 * c⁻¹) ≤ 1
      rw [map_mul, map_inv₀, hcv, inv_one, mul_one]
      exact x0.2
    · simp only [map_mul, map_inv₀, hcj]
      rw [← Finset.sum_mul, ← hc, mul_inv_cancel₀ hc0]
  · let B : Fin (Module.finrank k E) → RO E := fun i => ⟨b i, hbi i⟩
    have hdet := isUnit_det e hd B {a | ∃ c : k, (a : E) = algebraMap k E c}
      (fun i a ha => by
        obtain ⟨c, hc⟩ := ha
        apply Subtype.ext
        rw [he, hc, AlgEquiv.commutes])
      (fun x => by
        refine ⟨fun i => ⟨algebraMap k E (b.repr x i), algebraMap_le_one E ((hbr x).1 x.2 i)⟩,
          fun i => ⟨_, rfl⟩, ?_⟩
        apply Subtype.ext
        have h := b.sum_repr (x : E)
        simp only [Algebra.smul_def] at h
        rw [AddSubmonoidClass.coe_finset_sum]
        exact h.symm)
    set M : Matrix (Fin (Module.finrank k E)) (Fin (Module.finrank k E)) (RO E) :=
      Matrix.of fun i j => e j (B i) with hM
    refine ⟨fun i => ((M⁻¹ ⟨0, hpos⟩ i : RO E) : E), fun i => b i,
      fun i => ⟨(M⁻¹ ⟨0, hpos⟩ i).2, hbi i⟩, fun j hj => ?_⟩
    have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul M hdet) ⟨0, hpos⟩) ⟨j, hj⟩
    rw [Matrix.mul_apply] at h1
    have h2 := congrArg (fun z : RO E => (z : E)) h1
    simp only [AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul] at h2
    have h3 : ∀ i, ((M i ⟨j, hj⟩ : RO E) : E) = (σ ^ j) (b i) := fun i => rfl
    simp only [h3] at h2
    rw [h2, Matrix.one_apply]
    by_cases h0 : j = 0
    · subst h0; simp
    · have : (⟨0, hpos⟩ : Fin (Module.finrank k E)) ≠ ⟨j, hj⟩ := by
        intro h; exact h0 (congrArg Fin.val h).symm
      simp [h0, this]
end GlobalTheory.CompanionTheory.UnramDual
