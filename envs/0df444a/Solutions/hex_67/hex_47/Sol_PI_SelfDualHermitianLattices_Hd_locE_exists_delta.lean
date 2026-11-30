-- Prove2me | solution 1 for PI.SelfDualHermitianLattices.Hd.locE_exists_delta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:39:59.170417+00:00
-- url     : https://prove2.me/submissions/a39599e7-893e-4c4f-8ca2-4f58edecbac8

import Definitions.hex_c4.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HenselianStabilizerConjugacy_IsSelfDual
import Definitions.hex_0d.hex_d9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HenselianStabilizerConjugacy_LocEExistsDelta
import Theorems.hex_6f.hex_2e.Thm_PI_SelfDualHermitianLattices_Hd_locE_nontrivial
import Theorems.hex_35.hex_35.Thm_PI_SelfDualHermitianLattices_Hd_locE_algMap_mem
import Theorems.hex_0c.hex_c4.Thm_PI_SelfDualHermitianLattices_Hd_locE_exists_nonF
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_20.hex_6c.Thm_Formalism_MainNotions_StandardLattice_cj_cj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
set_option linter.style.haveILetI false
open ValuativeRel
open PI PI.SelfDualHermitianLattices PI.SelfDualHermitianLattices.Hd
open Formalism.MainNotions.S.Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
namespace PI.SelfDualHermitianLattices.Hd
theorem _root_.solution (L : LocE F E) [IsNonarchimedeanLocalField F] :
    ∃ δ : E, δ ∈ L.O ∧ δ ≠ 0 ∧ L.cj δ = -δ ∧ ∃ d : F, d ≠ 0 ∧ δ * δ = algebraMap F E d := by
  haveI := locE_nontrivial L
  haveI := L.reduced
  obtain ⟨s, hs⟩ := locE_exists_nonF L
  set δ0 := s - L.cj s with hδ0
  have hcj0 : L.cj δ0 = -δ0 := by rw [hδ0, map_sub, L.cj_cj]; ring
  have hne0 : δ0 ≠ 0 := by
    intro h0
    apply hs
    have : L.cj s = s := by rw [hδ0, sub_eq_zero] at h0; exact h0.symm
    obtain ⟨a, ha⟩ := (L.cj_fix s).mp this
    exact ⟨a, ha⟩
  have hfix : L.cj (δ0 * δ0) = δ0 * δ0 := by rw [map_mul, hcj0]; ring
  obtain ⟨d0, hd0⟩ := (L.cj_fix _).mp hfix
  have hd0ne : d0 ≠ 0 := by
    rintro rfl
    rw [map_zero] at hd0
    apply hne0
    have : IsNilpotent δ0 := ⟨2, by rw [pow_two]; exact hd0.symm⟩
    exact this.eq_zero
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝒪[F]) d0
  have hb0 : (b : F) ≠ 0 := by
    intro h
    have : b = 0 := Subtype.ext h
    exact (nonZeroDivisors.ne_zero hb) this
  have hmem : (b : F) * (b : F) * d0 ∈ 𝒪[F] := by
    rw [← hab]
    have : (b : F) * (b : F) * (algebraMap 𝒪[F] F a / algebraMap 𝒪[F] F b) = (b : F) * (a : F) := by
      change (b : F) * (b : F) * ((a : F) / (b : F)) = (b : F) * (a : F)
      field_simp
    rw [this]; exact mul_mem b.2 a.2
  refine ⟨algebraMap F E (b : F) * δ0, ?_, ?_, ?_, (b : F) * (b : F) * d0, ?_, ?_⟩
  · rw [L.O_def]
    apply IsIntegral.of_pow (n := 2) (by norm_num)
    have : (algebraMap F E (b : F) * δ0) ^ 2 = algebraMap F E ((b : F) * (b : F) * d0) := by
      rw [map_mul, map_mul, hd0]; ring
    rw [this, ← L.O_def]
    exact (locE_algMap_mem L).mpr hmem
  · intro h
    apply hne0
    have : algebraMap F E (b : F)⁻¹ * (algebraMap F E (b : F) * δ0) = δ0 := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hb0, map_one, one_mul]
    rw [← this, h, mul_zero]
  · rw [map_mul, hcj0, AlgEquiv.commutes]; ring
  · exact mul_ne_zero (mul_ne_zero hb0 hb0) hd0ne
  · rw [map_mul, map_mul, hd0]; ring
end PI.SelfDualHermitianLattices.Hd
