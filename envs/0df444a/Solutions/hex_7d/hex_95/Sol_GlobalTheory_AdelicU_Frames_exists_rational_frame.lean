-- Prove2me | solution 1 for GlobalTheory.AdelicU.Frames.exists_rational_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:40:36.858149+00:00
-- url     : https://prove2.me/submissions/37258cad-6703-42e8-8def-a9d5f6e53b4f

import Mathlib
import Definitions.hex_13.hex_f0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureExists
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Theorems.hex_02.hex_75.Thm_GlobalTheory_AdelicU_Frames_exists_smul_mem_of_mem_span
import Theorems.hex_b8.hex_26.Thm_GlobalTheory_AdelicU_Frames_single_mem_stdLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.Frames
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.AdelicU.Frames
theorem _root_.solution (L : Submodule (𝓞 E) (Fin n → E)) [hL : Submodule.IsLattice E L]
    (v : HeightOneSpectrum (𝓞 F)) : ∃ P : GL (Fin n) E,
      (∀ j, ∃ s : 𝓞 F, s ∉ v.asIdeal ∧ algebraMap F E s • (fun i => P.1 i j) ∈ L) ∧
      ∀ x ∈ L, ∃ s : 𝓞 F, s ∉ v.asIdeal ∧ algebraMap F E s • ((P⁻¹).1 *ᵥ x) ∈ stdLattice E n := by
  have hM : Algebra.algebraMapSubmonoid (𝓞 E) v.asIdeal.primeCompl ≤ nonZeroDivisors (𝓞 E) :=
    algebraMapSubmonoid_le_nonZeroDivisors_of_faithfulSMul _ v.asIdeal.primeCompl_le_nonZeroDivisors
  let A : Subalgebra (𝓞 E) E := Localization.subalgebra.ofField E _ hM
  have : IsLocalization (Algebra.algebraMapSubmonoid (𝓞 E) v.asIdeal.primeCompl) A :=
    Localization.subalgebra.isLocalization_ofField E _ _
  have : IsFractionRing A E := Localization.subalgebra.isFractionRing_ofField E _ _
  have : IsDedekindDomain A := IsLocalization.isDedekindDomain (𝓞 E) hM _
  have : IsPrincipalIdealRing A :=
    IsDedekindDomain.isPrincipalIdealRing_localization_over_prime (𝓞 E) v.asIdeal v.ne_bot
  have hA : ∀ a : A, ∃ s ∈ v.asIdeal.primeCompl, ∃ r : 𝓞 E, algebraMap F E s * algebraMap A E a = r := by
    rintro ⟨a, r, _, ⟨s, hs, rfl⟩, rfl⟩
    refine ⟨s, hs, r, ?_⟩
    have h0 : algebraMap (𝓞 E) E (algebraMap (𝓞 F) (𝓞 E) s) ≠ 0 :=
      (map_ne_zero_iff _ RingOfIntegers.coe_injective).2 (nonZeroDivisors.ne_zero (hM ⟨s, hs, rfl⟩))
    exact (mul_comm _ _).trans (inv_mul_cancel_right₀ h0 _)
  set N : Submodule A (Fin n → E) := Submodule.span A (L : Set (Fin n → E)) with hN
  have : Module.Finite A N := by
    obtain ⟨s, hs⟩ := hL.fg
    rw [Module.Finite.iff_fg]
    exact ⟨s, by rw [hN, ← hs, Submodule.span_span_of_tower]⟩
  let b := Module.Free.chooseBasis A N
  let u : Module.Free.ChooseBasisIndex A N → Fin n → E := fun i => (b i : Fin n → E)
  have hli : LinearIndependent E u :=
    (LinearIndependent.iff_fractionRing A E).mp (b.linearIndependent.map' N.subtype N.ker_subtype)
  have hspanA : Submodule.span A (Set.range u) = N := by
    have : Set.range u = N.subtype '' Set.range b := by rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hspan : ⊤ ≤ Submodule.span E (Set.range u) := by
    rw [← hL.span_eq_top, Submodule.span_le]
    intro x hx
    have hxN : x ∈ Submodule.span A (Set.range u) := by rw [hspanA]; exact Submodule.subset_span hx
    exact Submodule.span_le_restrictScalars A E _ hxN
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex A N) = n := by
    rw [← Module.finrank_eq_card_basis (Module.Basis.mk hli hspan), Module.finrank_fin_fun]
  let e := Fintype.equivFinOfCardEq hcard
  let P : Matrix (Fin n) (Fin n) E := Matrix.of fun a j => (u ∘ e.symm) j a
  have hP : IsUnit P := Matrix.linearIndependent_cols_iff_isUnit.mp (hli.comp _ e.symm.injective)
  refine ⟨hP.unit, fun j => exists_smul_mem_of_mem_span v.asIdeal.primeCompl hA (b (e.symm j)).2, fun x hx =>
    exists_smul_mem_of_mem_span v.asIdeal.primeCompl hA ?_⟩
  have hx' : x ∈ Submodule.span A (Set.range (u ∘ e.symm)) := by
    rw [EquivLike.range_comp, hspanA]; exact Submodule.subset_span hx
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 hx'
  have h1 : x = hP.unit.1 *ᵥ fun j => (c j : E) := by
    rw [← hc]
    funext i
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm (c j : E) (P i j)
  rw [h1, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, ← Finset.univ_sum_single fun j => (c j : E)]
  refine sum_mem fun j _ => ?_
  convert Submodule.smul_mem _ (c j) (Submodule.subset_span (R := A) (single_mem_stdLattice (E := E) j)) using 1
  rw [← Pi.single_smul]
  exact congrArg _ (mul_one _).symm
end GlobalTheory.AdelicU.Frames
