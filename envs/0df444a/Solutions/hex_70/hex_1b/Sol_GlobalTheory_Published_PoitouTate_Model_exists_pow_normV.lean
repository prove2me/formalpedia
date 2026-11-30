-- Prove2me | solution 1 for GlobalTheory.Published.PoitouTate.Model.exists_pow_normV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:49:26.887547+00:00
-- url     : https://prove2.me/submissions/861db177-d628-4987-87dd-cb25ecd54796

import Mathlib
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_0a.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CardH2GaussianField_d26bba19cb1ae273
import Theorems.hex_cc.hex_0d.Thm_GlobalTheory_Published_PoitouTate_Model_exists_pow_card
import Theorems.hex_86.hex_ea.Thm_ReciprocityTheory_Gal_valuation_eq_one_of_pow_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.PoitouTate GlobalTheory.Published.PoitouTate.Model
namespace GlobalTheory.Published.PoitouTate.Model
theorem _root_.solution {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 F)} (hA : IsPlaceOver A v)
    (g : Dec (F := F) A) {N : ℕ} (hN : N ≠ 0) {ξ : Ω} (hξ : ξ ^ N = 1) :
    ∃ i, A.valuation ((g : G F Ω) ξ - ξ ^ (normV v ^ i)) < 1 := by
  have hmem : ∀ x : 𝓞 F, algebraMap F Ω (x : F) ∈ A := fun x => by
    have h : IsIntegral ℤ (algebraMap F Ω (x : F)) := x.isIntegral_coe.map (algebraMap F Ω).toIntAlgHom
    have h' : IsIntegral A (algebraMap F Ω (x : F)) := h.tower_top
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h'
    rw [← hy]; exact y.2
  let f : 𝓞 F →+* A := ((algebraMap F Ω).comp (algebraMap (𝓞 F) F)).codRestrict A.toSubring hmem
  haveI := v.isMaximal
  letI : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field _
  haveI : Finite (𝓞 F ⧸ v.asIdeal) := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  letI : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
  letI : Algebra (𝓞 F ⧸ v.asIdeal) (IsLocalRing.ResidueField A) :=
    (Ideal.Quotient.lift v.asIdeal ((IsLocalRing.residue A).comp f) fun a ha => by
      rw [RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
      exact (hA a).2 ha).toAlgebra
  let g' : A.decompositionSubgroup F := g
  let σ : IsLocalRing.ResidueField A →ₐ[𝓞 F ⧸ v.asIdeal] IsLocalRing.ResidueField A :=
    { MulSemiringAction.toRingHom (A.decompositionSubgroup F) (IsLocalRing.ResidueField A) g' with
      commutes' := fun a => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        show g' • IsLocalRing.residue A (f a) = IsLocalRing.residue A (f a)
        rw [← IsLocalRing.ResidueField.residue_smul]
        congr 1
        exact Subtype.ext ((g : G F Ω).commutes _) }
  have hξA : ξ ∈ A := (A.valuation_le_one_iff ξ).1 (valuation_eq_one_of_pow_eq_one A hN hξ).le
  have hp : IsLocalRing.residue A ⟨ξ, hξA⟩ ^ N = 1 := by
    rw [← map_pow, ← map_one (IsLocalRing.residue A)]
    congr 1
    exact Subtype.ext hξ
  obtain ⟨i, hi⟩ := exists_pow_card σ (IsLocalRing.residue A ⟨ξ, hξA⟩)
    (IsIntegral.of_pow (Nat.pos_of_ne_zero hN) (by rw [hp]; exact isIntegral_one))
  refine ⟨i, ?_⟩
  have hi' : IsLocalRing.residue A (g' • ⟨ξ, hξA⟩ - ⟨ξ, hξA⟩ ^ (normV v ^ i)) = 0 := by
    rw [map_sub, map_pow, IsLocalRing.ResidueField.residue_smul, sub_eq_zero]
    have : normV v = Fintype.card (𝓞 F ⧸ v.asIdeal) := Nat.card_eq_fintype_card
    rw [this]; exact hi
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at hi'
  exact hi'
end GlobalTheory.Published.PoitouTate.Model
