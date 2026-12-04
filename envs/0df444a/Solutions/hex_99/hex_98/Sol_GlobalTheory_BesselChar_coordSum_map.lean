-- Prove2me | solution 1 for GlobalTheory.BesselChar.coordSum_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:16:21.745861+00:00
-- url     : https://prove2.me/submissions/d54e7d63-3038-47b2-a1be-edd8b79d1832

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Theorems.hex_45.hex_85.Thm_GlobalTheory_BesselChar_superSum_map
import Theorems.hex_a1.hex_92.Thm_GlobalTheory_BesselChar_mulVec_map
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BesselChar
variable {R : Type} [CommRing R] {n ρ : ℕ}
namespace GlobalTheory.BesselChar
theorem _root_.solution {S : Type} [CommRing S] (φ : R →+* S) (c : Fin ρ → R) (L : Matrix (Fin ρ) (Fin n) R)
    (E : Matrix (Fin n) (Fin ρ) R) (z : Fin n → R) (M : Matrix (Fin n) (Fin n) R) :
    coordSum (fun i => φ (c i)) (L.map φ) (E.map φ) (fun i => φ (z i)) (M.map φ) = φ (coordSum c L E z M) := by
  have hm : M.map φ - 1 = (M - 1).map φ := by
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _)]
  unfold coordSum
  rw [hm, ← Matrix.map_mul, ← Matrix.map_mul, mulVec_map, superSum_map]
end GlobalTheory.BesselChar
