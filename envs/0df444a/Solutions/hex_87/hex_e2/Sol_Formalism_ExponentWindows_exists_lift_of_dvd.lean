-- Prove2me | solution 1 for Formalism.ExponentWindows.exists_lift_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T19:50:06.522696+00:00
-- url     : https://prove2.me/submissions/b0ec6b12-3e5d-44af-ae1a-d0bfdeca0539

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_f0.hex_f7.Def_Formalism_GaussValuationBounds_GaussValueContraction_PhiIterXProof
import Definitions.hex_01.hex_e7.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_DescentEstimateDownUp
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply



set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.ExponentWindows
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) {r : ℕ} {V : Submodule O (Fin r → O)}
    (hV : Saturated ϖ V) (d : Fin r → O) (k : ℕ)
    (h : ∀ φ : (Fin r → O) →ₗ[O] O, (∀ v ∈ V, φ v = 0) → ϖ ^ k ∣ φ d) :
    ∃ lam : Fin r → O, d - ϖ ^ k • lam ∈ V := by
  have hpow : ∀ (n : ℕ) (v : Fin r → O), ϖ ^ n • v ∈ V → v ∈ V := by
    intro n
    induction n with
    | zero => intro v hv; simpa using hv
    | succ n ih =>
      intro v hv
      apply ih
      apply hV
      rw [smul_smul, ← pow_succ']
      exact hv
  have : Module.IsTorsionFree O ((Fin r → O) ⧸ V) := by
    refine Module.IsTorsionFree.of_smul_eq_zero (fun a q hq => ?_)
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective V q
    by_cases ha : a = 0
    · exact Or.inl ha
    right
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hq
    rw [Submodule.Quotient.mk_eq_zero]
    apply hpow n
    have := V.smul_mem (↑u⁻¹ : O) hq
    rwa [smul_smul, ← mul_assoc, Units.inv_mul, one_mul] at this
  obtain ⟨n, bs⟩ := Module.basisOfFiniteTypeTorsionFree' (R := O) (M := (Fin r → O) ⧸ V)
  have hdiv : ∀ j, ϖ ^ k ∣ bs.repr (V.mkQ d) j := fun j => by
    have := h ((bs.coord j).comp V.mkQ) (fun v hv => by
      simp [(Submodule.Quotient.mk_eq_zero V).mpr hv])
    simpa using this
  choose m hm using hdiv
  obtain ⟨lam, hlam⟩ := Submodule.Quotient.mk_surjective V (∑ j, m j • bs j)
  refine ⟨lam, ?_⟩
  rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
    hlam, sub_eq_zero, Finset.smul_sum]
  have hd := bs.sum_repr (V.mkQ d)
  rw [Submodule.mkQ_apply] at hd
  rw [← hd]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Submodule.mkQ_apply] at hm
  rw [hm j, smul_smul]
end Formalism.ExponentWindows
