-- Prove2me | solution 1 for GlobalTheory.ArchUnitaryUnimod.unimodularOver_infinite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:44:18.436178+00:00
-- url     : https://prove2.me/submissions/194c3ee4-9f9d-4f47-8ff3-ba7deb2999b5

import Mathlib
import Definitions.hex_0a.hex_66.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_AdelicUnitaryHaarMeasure
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_50.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ArchimedeanUnitaryGroupStabilisersUnimodular
import Theorems.hex_8e.hex_4d.Thm_GlobalTheory_ArchUnitaryUnimod_unimodularOver_of_artinian

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicUnimod
  GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryHaarMeasure
open Formalism.UG (UJ cT cT_mul)
open scoped TensorProduct NNReal
noncomputable section
open GlobalTheory GlobalTheory.ArchUnitaryUnimod
namespace GlobalTheory.ArchUnitaryUnimod
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → UnimodularOver (Ainf F) σ J := by
  intro F E _ _ _ _ _ σ hσ M J hJ
  have : T2Space (Ainf F) := inferInstanceAs (T2Space ((v : NumberField.InfinitePlace F) → v.Completion))
  have hsc : ∀ v : NumberField.InfinitePlace F, SecondCountableTopology v.Completion := fun v =>
    (NumberField.InfinitePlace.Completion.isometry_extensionEmbedding v).isEmbedding.secondCountableTopology
  have : SecondCountableTopology (Ainf F) :=
    inferInstanceAs (SecondCountableTopology ((v : NumberField.InfinitePlace F) → v.Completion))
  have : IsArtinianRing (Ainf F) := inferInstanceAs (IsArtinianRing ((v : NumberField.InfinitePlace F) → v.Completion))
  exact unimodularOver_of_artinian (Ainf F) hσ hJ
end GlobalTheory.ArchUnitaryUnimod
