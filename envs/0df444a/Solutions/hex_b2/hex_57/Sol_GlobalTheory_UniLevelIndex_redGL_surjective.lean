-- Prove2me | solution 1 for GlobalTheory.UniLevelIndex.redGL_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:58:33.013616+00:00
-- url     : https://prove2.me/submissions/8f0ff29a-c81c-494a-b798-90f2a3518477

import Mathlib
import Definitions.hex_60.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceHeckeOperatorScalarOnSpherical
import Definitions.hex_d1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryFiniteAdelesSplitPlaceDecomposition
import Definitions.hex_18.hex_a5.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsLevel
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_e3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PinsCardIndexRanks
import Definitions.hex_17.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelIndexLevelUnipotentCoprimePrime
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.L2
open Formalism.AUTREP (GAf)
noncomputable section
open GlobalTheory GlobalTheory.UniLevelIndex
open IsDedekindDomain.HeightOneSpectrum
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => NumberField.maximalRealSubfield L
variable (v : HeightOneSpectrum (𝓞 (NumberField.maximalRealSubfield L)))
namespace GlobalTheory.UniLevelIndex
theorem _root_.solution (n : ℕ) : Function.Surjective (redGL v n) := by
  intro M
  choose A hA using fun i j => (IsLocalRing.residue_surjective (R := v.adicCompletionIntegers L⁺))
    ((M : Matrix (Fin n) (Fin n) (IsLocalRing.ResidueField (v.adicCompletionIntegers L⁺))) i j)
  let B : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers L⁺).toSubring := fun i j => ofVS v (A i j)
  have hB : ((IsLocalRing.residue (v.adicCompletionIntegers L⁺)).comp (toVS v)).mapMatrix B = M := by
    ext i j
    exact hA i j
  have hu : IsUnit ((toVS v).mapMatrix B).det := by
    have e : (IsLocalRing.residue (v.adicCompletionIntegers L⁺)).mapMatrix ((toVS v).mapMatrix B) =
        (M : Matrix (Fin n) (Fin n) _) := by
      rw [← hB]; ext i j; rfl
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det, e]
    exact (Matrix.isUnits_det_units M).ne_zero
  have hBB : (ofVS v).mapMatrix ((toVS v).mapMatrix B) = B := by
    ext i j
    rfl
  have hdet : IsUnit B.det := by
    rw [← hBB, ← RingHom.map_det]
    exact hu.map (ofVS v)
  exact ⟨Matrix.nonsingInvUnit B hdet, Units.ext hB⟩
end GlobalTheory.UniLevelIndex
