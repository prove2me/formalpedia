-- Prove2me | solution 1 for GlobalTheory.MaxLatStruct.inert_of_tors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:43:31.553428+00:00
-- url     : https://prove2.me/submissions/c6f29bf0-dc07-4e02-9cd5-f1a267caa7f7

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_de.hex_9f.Def_Formalism_HermitianLattices_HermitianLatticesProofs_UnimodUnramUnique
import Definitions.hex_91.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MaximalHermitianLatticeLocalStructureDiscriminan
import Theorems.hex_d7.hex_5f.Thm_GlobalTheory_MaxLatStruct_dual_left
import Theorems.hex_61.hex_c9.Thm_GlobalTheory_MaxLatStruct_mem_of_int
import Theorems.hex_43.hex_88.Thm_Formalism_HermitianLatticesTheory_dualBasic_mem_dual
import Theorems.hex_32.hex_89.Thm_Formalism_HermitianLatticesTheory_locDual_alg_mem
import Theorems.hex_b6.hex_f1.Thm_Formalism_HermitianLatticesTheory_locDual_h_smul_left
import Theorems.hex_c2.hex_c8.Thm_Formalism_HermitianLatticesTheory_locDual_h_smul_right
import Theorems.hex_d3.hex_ec.Thm_Formalism_HermitianLatticesTheory_locDual_one_mul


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
    (hM : IsMaxLat h M) {P : Ideal R} (hP : P.IsMaximal) {y : V} (hy : y ∈ dual h M)
    (hPy : ∀ p ∈ P, p • y ∈ M) (hyM : y ∉ M) : ∀ r, σ r ∈ P ↔ r ∈ P := by
  have hσσ : ∀ r, σ (σ r) = r := fun r => IsFractionRing.injective R K (by rw [hσ, hσ, star_star])
  have key : ∀ r ∈ P, σ r ∈ P := by
    intro r hr
    by_contra hn
    obtain ⟨c, p, hp, hcp⟩ := hP.exists_inv hn
    apply hyM
    apply mem_of_int hσ hs hM hy
    have : h y y = algebraMap R K c * h (r • y) y + h y (p • y) := by
      rw [locDual_h_smul_left, locDual_h_smul_right, ← hσ, ← mul_assoc, ← add_mul, ← map_mul, ← map_add,
        hcp, map_one, one_mul]
    rw [this]
    exact Submodule.add_mem _ (locDual_one_mul (locDual_alg_mem _)
      ((dualBasic_mem_dual h M y).1 hy _ (hPy r hr))) (dual_left hσ hs hy (hPy p hp))
  exact fun r => ⟨fun hr => hσσ r ▸ key _ hr, key r⟩
end GlobalTheory.MaxLatStruct
