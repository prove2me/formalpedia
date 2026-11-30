-- Prove2me | solution 1 for GlobalTheory.MaxLatStruct.mem_of_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:38:28.91047+00:00
-- url     : https://prove2.me/submissions/c872cb93-bdd6-469f-8010-b3d7c742b60f

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_de.hex_9f.Def_Formalism_HermitianLattices_HermitianLatticesProofs_UnimodUnramUnique
import Definitions.hex_91.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MaximalHermitianLatticeLocalStructureDiscriminan
import Theorems.hex_d7.hex_5f.Thm_GlobalTheory_MaxLatStruct_dual_left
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
omit [IsDedekindDomain R] [IsFractionRing R K]
namespace GlobalTheory.MaxLatStruct
theorem _root_.solution (hσ : ∀ r, algebraMap R K (σ r) = star (algebraMap R K r)) (hs : h.IsSymm)
    (hM : IsMaxLat h M) {y : V} (hy : y ∈ dual h M) (hyy : h y y ∈ (1 : Submodule R K)) : y ∈ M := by
  have hN : IsIntLat h (M ⊔ Submodule.span R {y}) := by
    refine ⟨⟨hM.1.1.fg.sup (Submodule.fg_span_singleton y), ?_⟩, ?_⟩
    · rw [eq_top_iff, ← hM.1.1.span_eq_top]
      exact Submodule.span_mono (le_sup_left : M ≤ M ⊔ Submodule.span R {y})
    · intro u hu v hv
      obtain ⟨m, hm, u', hu', rfl⟩ := Submodule.mem_sup.1 hu
      obtain ⟨n, hn, v', hv', rfl⟩ := Submodule.mem_sup.1 hv
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hu'
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hv'
      rw [map_add h, LinearMap.add_apply, map_add, map_add]
      refine Submodule.add_mem _ (Submodule.add_mem _ (hM.1.2 m hm n hn) ?_) (Submodule.add_mem _ ?_ ?_)
      · exact (dualBasic_mem_dual h M _).1 (Submodule.smul_mem _ b hy) m hm
      · exact dual_left hσ hs (Submodule.smul_mem _ a hy) hn
      · rw [locDual_h_smul_left, locDual_h_smul_right, ← hσ]
        exact locDual_one_mul (locDual_alg_mem _) (locDual_one_mul (locDual_alg_mem _) hyy)
  rw [← hM.2 _ hN le_sup_left]
  exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)
end GlobalTheory.MaxLatStruct
