-- Prove2me | solution 1 for GlobalTheory.Mass.CyclicGenus.exists_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T21:52:47.672253+00:00
-- url     : https://prove2.me/submissions/88db638a-ba30-40bd-97b0-3b61f126d173

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_81.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeDiscriminantOrderNeZeroUnimodula
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryOfUnimodularLatticesAtPlace
import Definitions.hex_86.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnimodularOverlatticeCyclicSplitDiscrimina
import Definitions.hex_b9.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StarMemLocR
import Definitions.hex_31.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CyclicDiscriminantLatticesFormOneGenus
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_7d.hex_e7.Thm_GlobalTheory_IsGradedMap_liftQ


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
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.CyclicGenus
variable {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
namespace GlobalTheory.Mass.CyclicGenus
theorem _root_.solution {A B : Submodule R W} {I : Ideal R} (x : W) (hx : x ∈ A)
    (hI : ∀ r : R, r • x ∈ B ↔ r ∈ I) :
    ∃ f : (R ⧸ I) →ₗ[R] (A ⧸ B.comap A.subtype), Function.Injective f ∧
      ∀ r : R, f (Submodule.Quotient.mk r) = Submodule.Quotient.mk (r • ⟨x, hx⟩) := by
  let φ : R →ₗ[R] (A ⧸ B.comap A.subtype) :=
    LinearMap.toSpanSingleton R _ (Submodule.Quotient.mk ⟨x, hx⟩)
  have hφ : ∀ r, φ r = Submodule.Quotient.mk (r • ⟨x, hx⟩) := fun r => by
    rw [Submodule.Quotient.mk_smul]; rfl
  have hk : LinearMap.ker φ = I := by
    ext r
    rw [LinearMap.mem_ker, hφ, Submodule.Quotient.mk_eq_zero, ← hI]; rfl
  refine ⟨Submodule.liftQ I φ hk.ge, ?_, fun r => hφ r⟩
  rw [← LinearMap.ker_eq_bot]
  exact Submodule.ker_liftQ_eq_bot _ _ _ hk.le
end GlobalTheory.Mass.CyclicGenus
