-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SphTheta.RowIwasawa.modulus_mRow_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:41:42.69805+00:00
-- url     : https://prove2.me/submissions/4a2abbc8-7c04-44e7-ad90-4ca815470fc3

import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_1e.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTemperedBoundDetOne
import Definitions.hex_98.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaCoordinatesBoundedRegion
import Definitions.hex_d9.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusEntryLeMRow
import Theorems.hex_f3.hex_3d.Thm_GlobalTheory_CompanionTheory_SphTheta_RowIwasawa_modulus_mRow
import Theorems.hex_f3.hex_de.Thm_GlobalTheory_CompanionTheory_SphTheta_RowIwasawa_modulus_entry_le_mRow
import Theorems.hex_7a.hex_bc.Thm_GlobalTheory_CompanionTheory_SphTheta_RowIwasawa_modulus_comb_le
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply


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
theorem _root_.solution (g k : GL (Fin 2) F) (hk : ∀ i j, k.val i j ∈ 𝒪[F]) :
    modulus (mRow (g * k)) ≤ modulus (mRow g) := by
  have key : ∀ j, modulus ((g * k).val 1 j) ≤ modulus (mRow g) := fun j => by
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact modulus_comb_le (modulus_entry_le_mRow g 0) (modulus_entry_le_mRow g 1) (hk 0 j) (hk 1 j)
  rw [modulus_mRow]
  exact max_le (key 0) (key 1)
end GlobalTheory.CompanionTheory.SphTheta.RowIwasawa
