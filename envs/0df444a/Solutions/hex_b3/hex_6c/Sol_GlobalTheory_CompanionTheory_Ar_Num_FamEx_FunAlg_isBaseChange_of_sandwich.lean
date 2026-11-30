-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg.isBaseChange_of_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:05:35.210221+00:00
-- url     : https://prove2.me/submissions/324756a0-2b80-4f3a-a550-f4683ecf2036

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_e2.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeOfFiniteProjective
import Definitions.hex_ae.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MulMemSqOfSmulEqZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω) {T W : Type} [CommGroup T]
namespace GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg
theorem _root_.solution [Fintype W] (L : Submodule R (W → Ω)) (c : R) (hc : (c : Ω) ≠ 0)
    (h1 : ∀ g ∈ L, ∀ a, g a ∈ R) (h2 : ∀ g : W → Ω, (∀ a, g a ∈ R) → (c : Ω) • g ∈ L) :
    IsBaseChange Ω L.subtype := by
  classical
  have hb : ∀ a : W, (c : Ω) • (Pi.single a (1 : Ω) : W → Ω) ∈ L := fun a => h2 _ fun b => by
    by_cases h : b = a
    · subst h; simp [R.one_mem]
    · simp [Pi.single_apply, h, R.zero_mem]
  let bas : W → L := fun a => ⟨_, hb a⟩
  have hsum : ∀ l : L, ∑ a, (⟨(l : W → Ω) a, h1 _ l.2 a⟩ : R) • bas a = c • l := by
    intro l
    apply Subtype.ext
    ext x
    simp [bas, Pi.single_apply, Subalgebra.smul_def, mul_comm]
  apply IsBaseChange.of_lift_unique
  intro Q _ _ _ _ g
  let g' : (W → Ω) →ₗ[Ω] Q := ∑ a, (LinearMap.proj a : (W → Ω) →ₗ[Ω] Ω).smulRight ((c : Ω)⁻¹ • g (bas a))
  have hg' : ∀ h : W → Ω, g' h = ∑ a, h a • ((c : Ω)⁻¹ • g (bas a)) := fun h => by
    simp [g', LinearMap.sum_apply]
  have hgs : ∀ (r : R) (l : L), g (r • l) = (r : Ω) • g l := fun r l => by
    rw [LinearMap.map_smul]
    exact (algebraMap_smul Ω r (g l)).symm
  refine ⟨g', ?_, fun g'' hg'' => ?_⟩
  · ext l
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, Submodule.subtype_apply]
    rw [hg']
    have h3 : ∀ a, ((l : W → Ω) a) • ((c : Ω)⁻¹ • g (bas a)) =
        (c : Ω)⁻¹ • g ((⟨(l : W → Ω) a, h1 _ l.2 a⟩ : R) • bas a) := by
      intro a
      rw [hgs]
      exact smul_comm _ _ _
    rw [Finset.sum_congr rfl fun a _ => h3 a, ← Finset.smul_sum, ← map_sum, hsum, hgs, smul_smul,
      inv_mul_cancel₀ hc, one_smul]
  · apply LinearMap.ext
    intro h
    have h3 : ∀ a, g'' ((c : Ω) • (Pi.single a (1 : Ω) : W → Ω)) = g (bas a) := fun a =>
      LinearMap.congr_fun hg'' (bas a)
    rw [hg']
    have h4 : h = ∑ a, (h a * (c : Ω)⁻¹) • ((c : Ω) • (Pi.single a (1 : Ω) : W → Ω)) := by
      ext x
      simp [Finset.sum_apply, Pi.single_apply, inv_mul_cancel_right₀ hc]
    conv_lhs => rw [h4]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, h3, mul_smul]
end GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg
