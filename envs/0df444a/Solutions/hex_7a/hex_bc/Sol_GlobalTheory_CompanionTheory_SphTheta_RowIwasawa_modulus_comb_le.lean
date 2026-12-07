-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SphTheta.RowIwasawa.modulus_comb_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:01:55.59584+00:00
-- url     : https://prove2.me/submissions/56cc67eb-c219-402b-8a8f-0e727d1e5696

import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_1e.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTemperedBoundDetOne
import Definitions.hex_98.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaCoordinatesBoundedRegion
import Definitions.hex_d9.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusEntryLeMRow
import Theorems.hex_e3.hex_08.Thm_GlobalTheory_CompanionTheory_SphTheta_RowIwasawa_modulus_add_le_sup
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_25.hex_2d.Thm_GroundTheory_LocalField_modulus_le_one_iff
import Theorems.hex_55.hex_9d.Thm_GroundTheory_LocalField_modulus_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.SphTheta.RowIwasawa
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.SphTheta.RowIwasawa
theorem _root_.solution {u v s t : F} {B : NNReal} (hu : modulus u ≤ B) (hv : modulus v ≤ B)
    (hs : s ∈ 𝒪[F]) (ht : t ∈ 𝒪[F]) : modulus (u * s + v * t) ≤ B := by
  refine (modulus_add_le_sup _ _).trans (max_le ?_ ?_)
  · rw [modulus_mul]
    exact (mul_le_of_le_one_right' (modulus_le_one_iff.2 hs)).trans hu
  · rw [modulus_mul]
    exact (mul_le_of_le_one_right' (modulus_le_one_iff.2 ht)).trans hv
end GlobalTheory.CompanionTheory.SphTheta.RowIwasawa
