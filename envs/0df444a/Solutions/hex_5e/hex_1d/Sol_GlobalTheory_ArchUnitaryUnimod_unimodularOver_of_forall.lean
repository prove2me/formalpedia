-- Prove2me | solution 1 for GlobalTheory.ArchUnitaryUnimod.unimodularOver_of_forall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:38:38.573992+00:00
-- url     : https://prove2.me/submissions/7b3cc156-f7be-4d19-9f21-dc12b904151e

import Mathlib
import Definitions.hex_0a.hex_66.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_AdelicUnitaryHaarMeasure
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_50.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ArchimedeanUnitaryGroupStabilisersUnimodular
import Theorems.hex_f9.hex_46.Thm_GlobalTheory_ArchUnitaryUnimod_isUnimodularLC_of_equiv
import Theorems.hex_0e.hex_71.Thm_GlobalTheory_ArchUnitaryUnimod_exists_stab_equiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open MeasureTheory NumberField IsDedekindDomain Matrix Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicUnimod
  GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryHaarMeasure
open Formalism.UG (UJ cT cT_mul)
open scoped TensorProduct NNReal
noncomputable section
namespace GlobalTheory.ArchUnitaryUnimod
section Blocks
variable {A : Type} [CommRing A] {n m k : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype k] [DecidableEq k] {σ : A →+* A} {J : Matrix n n A}
  {B : Matrix n m A} {C : Matrix m n A} {X : Matrix n k A} {Y : Matrix k n A}
end Blocks
private theorem isTopologicalRing_tensorProduct {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R] :
    IsTopologicalRing (R ⊗[F] E) := by
  have : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  have : IsModuleTopology R (R ⊗[F] E) := ⟨rfl⟩
  exact IsModuleTopology.isTopologicalRing R (R ⊗[F] E)
section Points
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R]
end Points
end GlobalTheory.ArchUnitaryUnimod
end
end

set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicUnimod
  GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryHaarMeasure
open Formalism.UG (UJ cT cT_mul)
open scoped TensorProduct NNReal
noncomputable section
open GlobalTheory GlobalTheory.ArchUnitaryUnimod
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R]
namespace GlobalTheory.ArchUnitaryUnimod
theorem _root_.solution (hss : ∀ x, σ (σ x) = x)
    (h : ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → IsUnimodularLC (HA R σ J))
    {M : ℕ} {J : Matrix (Fin M) (Fin M) E} (hJ : IsHermND σ J) : UnimodularOver R σ J := by
  refine ⟨h M J hJ, fun x hx => ?_⟩
  obtain ⟨M', J', hJ', ⟨e⟩⟩ := exists_stab_equiv R hss hJ x hx
  have := isTopologicalRing_tensorProduct (F := F) (E := E) R
  have : IsTopologicalGroup (HA R σ J) :=
    inferInstanceAs (IsTopologicalGroup ↥(Formalism.UG.UJ (sigR R σ) (JR R J)))
  have : BorelSpace (HA R σ J) := ⟨rfl⟩
  exact isUnimodularLC_of_equiv (h M' J' hJ') e
end GlobalTheory.ArchUnitaryUnimod
