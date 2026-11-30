-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatakeBound.LargeLattice.stability
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:01:56.092967+00:00
-- url     : https://prove2.me/submissions/28167dcb-4acc-48ed-9724-8cd504ce39a9

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_1a.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfDiv
import Theorems.hex_e3.hex_8b.Thm_GlobalTheory_CompanionTheory_SatakeBound_LargeLattice_lat_mono
import Theorems.hex_0a.hex_03.Thm_GlobalTheory_CompanionTheory_SatakeBound_LargeLattice_exists_mem_lat
import Theorems.hex_81.hex_a8.Thm_GlobalTheory_CompanionTheory_SatakeBound_LargeLattice_g0_div
import Theorems.hex_09.hex_04.Thm_GlobalTheory_CompanionTheory_SatakeBound_LargeLattice_g0_image
import Theorems.hex_df.hex_ee.Thm_GlobalTheory_CompanionTheory_SatakeBound_LargeLattice_continuous_of_periodic
import Theorems.hex_7d.hex_7a.Thm_GlobalTheory_CompanionTheory_SatakeBound_LargeLattice_integral_image_eq
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBound GlobalTheory.CompanionTheory.SatakeBound.LargeLattice
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.SatakeBound.LargeLattice
theorem _root_.solution : L0 → L1 → L2 := by
  intro hL0 hL1 F _ _ _ _ _ _ μ _ ψ hψ k c c' f hf₁ hf₂ g hg
  have hfc : Continuous f := continuous_of_periodic hf₁
  have hcomp := ((hL0 F μ ψ hψ).2 (k + 1)).1
  have himg : IsCompact ((fun x => (g : Matrix (Fin (k + 1)) (Fin (k + 1)) F) *ᵥ x) ''
      lat F (k + 1) 0) :=
    (hcomp 0).1.image (Continuous.matrix_mulVec continuous_const continuous_id)
  obtain ⟨M₁, hM₁⟩ : ∃ M, (fun x => (g : Matrix (Fin (k + 1)) (Fin (k + 1)) F) *ᵥ x) ''
      lat F (k + 1) 0 ⊆ lat F (k + 1) M := by
    refine himg.elim_directed_cover (fun M => lat F (k + 1) M) (fun M => (hcomp M).2.1) ?_
      (directed_of_isDirected_le fun _ _ h => lat_mono h)
    intro x _
    exact Set.mem_iUnion.2 (exists_mem_lat x)
  rw [integral_image_eq hL0 hL1 μ ψ hψ hfc hf₂ g hg
      (hM₁.trans (lat_mono (le_max_left M₁ (c + 1)))),
    ← g0_image (k + 1) c,
    integral_image_eq hL0 hL1 μ ψ hψ hfc hf₂ (g0 (k + 1) c) (g0_div (k + 1) c)
      (M := max M₁ (c + 1))
      ((g0_image (k + 1) c).subset.trans (lat_mono (le_max_right M₁ (c + 1))))]
end GlobalTheory.CompanionTheory.SatakeBound.LargeLattice
