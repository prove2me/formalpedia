-- Prove2me | solution 1 for GlobalTheory.ArchUnitaryUnimod.unimodularOver_of_artinian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:30:23.832134+00:00
-- url     : https://prove2.me/submissions/0bfb4b9b-1df9-4e12-b703-8f0c98f8d117

import Mathlib
import Definitions.hex_0a.hex_66.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_AdelicUnitaryHaarMeasure
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_50.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ArchimedeanUnitaryGroupStabilisersUnimodular
import Theorems.hex_5e.hex_1d.Thm_GlobalTheory_ArchUnitaryUnimod_unimodularOver_of_forall
import Theorems.hex_12.hex_5c.Thm_GlobalTheory_ArchUnitaryUnimod_isUnimodularLC_of_artinian
import Theorems.hex_88.hex_83.Thm_GlobalTheory_HermLineZeros_conj_invol
import Theorems.hex_79.hex_8c.Thm_GlobalTheory_HermLineZeros_exists_conj_ne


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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R]
namespace GlobalTheory.ArchUnitaryUnimod
theorem _root_.solution [LocallyCompactSpace R] [SecondCountableTopology R] [T2Space R]
    [IsArtinianRing R] (hσ : IsCMExt F E σ) {M : ℕ} {J : Matrix (Fin M) (Fin M) E} (hJ : IsHermND σ J) :
    UnimodularOver R σ J := by
  have hss : ∀ e, σ (σ e) = e := GlobalTheory.HermLineZeros.conj_invol hσ
  obtain ⟨d, hd⟩ := GlobalTheory.HermLineZeros.exists_conj_ne hσ
  exact unimodularOver_of_forall R hss (fun M' J' hJ' => isUnimodularLC_of_artinian R hss (δ := d - σ d)
    (sub_ne_zero.mpr (Ne.symm hd)) (by rw [map_sub, hss]; ring) hJ') hJ
end GlobalTheory.ArchUnitaryUnimod
