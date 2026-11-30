-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Crv.DegEquiv.deg_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:40:11.910135+00:00
-- url     : https://prove2.me/submissions/237e54c2-5c94-4b65-90b7-702497f972fa

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_0f.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DegreeInvariantLinearEquiv
import Theorems.hex_b1.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_Crv_DegEquiv_isLatOf_tr
import Theorems.hex_5d.hex_1e.Thm_GlobalTheory_CompanionTheory_Ar_Crv_DegEquiv_det_tr
import Theorems.hex_6d.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_Crv_Inhab_deg_eq
import Theorems.hex_f2.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_Crv_Inhab_v_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Crv.DegEquiv
open GlobalTheory.CompanionTheory.Ar.Crv
variable {K : Type} [Field K] (C : ACurve K) {V : Type} [AddCommGroup V] [Module K V]
  {V' : Type} [AddCommGroup V'] [Module K V']
namespace GlobalTheory.CompanionTheory.Ar.Crv.DegEquiv
theorem _root_.solution : ∀ (K : Type) [Field K] (C : ACurve K) (V : Type) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (V' : Type) [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
    (L : C.I → AddSubgroup V) (L' : C.I → AddSubgroup V') (e : V ≃ₗ[K] V'),
    IsBun C L → (∀ i x, x ∈ L i ↔ e x ∈ L' i) → IsBun C L' ∧ deg C L' = deg C L := by
  intro K _ C V _ _ _ V' _ _ _ L L' e ⟨hl, b0, hb0⟩ h
  choose b hb using hl
  have hb' : ∀ i, IsLatOf C i (tr e (b i)) (L' i) := fun i => isLatOf_tr C e (hb i) (h i)
  refine ⟨⟨fun i => ⟨_, hb' i⟩, tr e b0,
    hb0.subset fun i hi hc => hi (isLatOf_tr C e hc (h i))⟩, ?_⟩
  rw [Inhab.deg_eq C _ hb', Inhab.deg_eq C _ hb]
  set c := (Module.finBasis K V').det (tr e (Module.finBasis K V)) with hc
  have hc0 : c ≠ 0 := ((Module.finBasis K V').isUnit_det _).ne_zero
  have hd0 : ∀ i, (Module.finBasis K V).det (b i) ≠ 0 := fun i =>
    ((Module.finBasis K V).isUnit_det _).ne_zero
  have h1 : ∀ i, (C.w i : ℤ) * WithZero.log (C.v i ((Module.finBasis K V').det (tr e (b i)))) =
      (C.w i : ℤ) * WithZero.log (C.v i c) +
        (C.w i : ℤ) * WithZero.log (C.v i ((Module.finBasis K V).det (b i))) := by
    intro i
    rw [← Module.Basis.det_mul_det _ (tr e (Module.finBasis K V)), det_tr, ← hc, map_mul,
      WithZero.log_mul ((Valuation.ne_zero_iff _).2 hc0) ((Valuation.ne_zero_iff _).2 (hd0 i)),
      mul_add]
  simp only [h1]
  rw [finsum_add_distrib, C.prod c hc0, zero_add]
  · exact (C.fin c hc0).subset fun i hi h1 => hi (by simp [h1])
  · refine (hb0.union (C.fin _ ((Module.finBasis K V).isUnit_det b0).ne_zero)).subset
      fun i hi => ?_
    by_contra hn
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hn
    apply hi
    show (C.w i : ℤ) * WithZero.log (C.v i ((Module.finBasis K V).det (b i))) = 0
    rw [← Module.Basis.det_mul_det _ b0, map_mul, hn.2, Inhab.v_det C hn.1 (hb i)]
    simp
end GlobalTheory.CompanionTheory.Ar.Crv.DegEquiv
