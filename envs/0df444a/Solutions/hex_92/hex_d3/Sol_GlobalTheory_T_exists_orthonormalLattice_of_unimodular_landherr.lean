-- Prove2me | solution 1 for GlobalTheory.T.exists_orthonormalLattice_of_unimodular_landherr
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:06:23.89031+00:00
-- url     : https://prove2.me/submissions/594dbbb1-dbe4-4be4-a1da-16143eec0f60

import Mathlib
import Definitions.hex_29.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalLatticeOfUnimodularLandherr
import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_76.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalLatticeOfUnimodularLandherrStatement
import Theorems.hex_b2.hex_50.Thm_GlobalTheory_Mass_exists_orthoLattice_of_unimodular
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
set_option maxHeartbeats 1000000
theorem solution : ∀ (K : Type) [Field K] [NumberField K] [StarRing K], IsCMUnram K → (∀ (W : Type) [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W] (k : W →ₗ⋆[K] W →ₗ[K] K), k.IsSymm → PD k → (∃ L : Submodule (𝓞 K) W, Submodule.IsLattice K L ∧ IsUnimodular k L) → ∃ I : Submodule (𝓞 K) W, IsOrthoLattice k I (Module.finrank K W)) := by
  first | exact @GlobalTheory.Mass.exists_orthoLattice_of_unimodular | exact GlobalTheory.Mass.exists_orthoLattice_of_unimodular | (intros; apply GlobalTheory.Mass.exists_orthoLattice_of_unimodular <;> assumption)
