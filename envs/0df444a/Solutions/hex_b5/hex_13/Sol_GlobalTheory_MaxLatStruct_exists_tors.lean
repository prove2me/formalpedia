-- Prove2me | solution 1 for GlobalTheory.MaxLatStruct.exists_tors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:55:28.229429+00:00
-- url     : https://prove2.me/submissions/4f1dfb87-becc-4755-8c97-b0e3d6d80436

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_de.hex_9f.Def_Formalism_HermitianLattices_HermitianLatticesProofs_UnimodUnramUnique
import Definitions.hex_91.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MaximalHermitianLatticeLocalStructureDiscriminan
import Theorems.hex_a8.hex_09.Thm_GlobalTheory_MaxLatStruct_inert_of_tors
import Theorems.hex_72.hex_a6.Thm_GlobalTheory_MaxLatStruct_tors_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.MaxLatStruct
variable {R K V : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [StarRing K] [Algebra R K]
  [IsFractionRing R K] [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {M : Submodule R V} {σ : R →+* R}
namespace GlobalTheory.MaxLatStruct
theorem _root_.solution (hσ : ∀ r, algebraMap R K (σ r) = star (algebraMap R K r)) (hs : h.IsSymm)
    (hM : IsMaxLat h M) (hJ : M.colon (dual h M : Set V) ≠ ⊥) {P : Ideal R} (hP : P.IsMaximal)
    (hJP : M.colon (dual h M : Set V) ≤ P) :
    (∃ y ∈ dual h M, (∀ p ∈ P, p • y ∈ M) ∧ y ∉ M) ∧ (∀ r, σ r ∈ P ↔ r ∈ P) ∧
      ∃ s ∉ P, ∀ z ∈ dual h M, ∀ p ∈ P, p • s • z ∈ M := by
  obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.2 hJP
  have hI0 : I ≠ 0 := by
    rintro rfl
    exact hJ (by rw [hI, mul_zero]; rfl)
  have hkill : ∀ r ∈ I, ∀ z ∈ dual h M, ∀ p ∈ P, p • r • z ∈ M := fun r hr z hz p hp => by
    rw [smul_smul]
    exact Submodule.mem_colon.1 (hI ▸ Ideal.mul_mem_mul hp hr) z hz
  have hnle : ¬ I ≤ M.colon (dual h M : Set V) := by
    intro hle
    rw [hI, ← Ideal.dvd_iff_le] at hle
    have h1 : P * I ∣ 1 * I := by rwa [one_mul]
    rw [mul_dvd_mul_iff_right hI0] at h1
    exact hP.ne_top (Ideal.isUnit_iff.1 (isUnit_of_dvd_one h1))
  have hy : ∃ y ∈ dual h M, (∀ p ∈ P, p • y ∈ M) ∧ y ∉ M := by
    by_contra hcon
    push Not at hcon
    exact hnle fun r hr => Submodule.mem_colon.2 fun z hz =>
      hcon _ (Submodule.smul_mem _ r hz) (hkill r hr z hz)
  obtain ⟨y, hy1, hy2, hy3⟩ := hy
  have hin := inert_of_tors hσ hs hM hP hy1 hy2 hy3
  refine ⟨⟨y, hy1, hy2, hy3⟩, hin, ?_⟩
  have hIP : ¬ I ≤ P := by
    intro hle
    obtain ⟨I', hI'⟩ := Ideal.dvd_iff_le.2 hle
    apply hnle
    rw [hI', Ideal.mul_le]
    intro p hp r hr
    refine Submodule.mem_colon.2 fun z hz => ?_
    rw [mul_smul]
    refine tors_sq hσ hs hM hin (Submodule.smul_mem _ r hz) (fun q hq => ?_) p hp
    rw [smul_smul]
    refine Submodule.mem_colon.1 ?_ z hz
    rw [hI, hI', ← mul_assoc]
    exact Ideal.mul_mem_mul hq hr
  obtain ⟨s, hs1, hs2⟩ := Set.not_subset.1 hIP
  exact ⟨s, hs2, hkill s hs1⟩
end GlobalTheory.MaxLatStruct
