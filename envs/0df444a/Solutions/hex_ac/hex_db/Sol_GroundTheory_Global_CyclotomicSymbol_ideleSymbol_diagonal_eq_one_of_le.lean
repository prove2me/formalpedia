-- Prove2me | solution 1 for GroundTheory.Global.CyclotomicSymbol.ideleSymbol_diagonal_eq_one_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:01:15.297707+00:00
-- url     : https://prove2.me/submissions/5b7b48a7-76dc-4e65-915d-ccf6698b29c2

import Mathlib
import Definitions.hex_aa.hex_d7.Def_GroundTheory_GlobalFields_NormResidueSymbol_Functorial
import Definitions.hex_49.hex_8f.Def_GroundTheory_GlobalFields_NormResidueSymbol_Rational
import Definitions.hex_99.hex_2c.Def_GroundTheory_GlobalFields_NormResidueSymbol_Surjective
import Definitions.hex_2c.hex_a2.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicBase
import Theorems.hex_d7.hex_e6.Thm_GroundTheory_Global_CyclotomicSymbol_ideleSymbol_diagonal_eq_one
import Theorems.hex_11.hex_2d.Thm_GroundTheory_Global_RationalSymbol_ideleSymbol_diagonal_eq_one
import Theorems.hex_5b.hex_3b.Thm_GroundTheory_Global_restrictNormal_ideleSymbol


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup IntermediateField
noncomputable section
open GroundTheory.Global.CyclotomicSymbol
variable {K : Type*} [Field K] [NumberField K] (L M : Type*) [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
  [IsGalois K L] [IsGalois K M] [IsMulCommutative (L ≃ₐ[K] L)] [IsMulCommutative (M ≃ₐ[K] M)]
namespace GroundTheory.Global.CyclotomicSymbol
theorem _root_.solution (S : Set ℕ) [IsCyclotomicExtension S K M] (a : Kˣ) :
    ideleSymbol K L (diagonal K a) = 1 := by
  rw [← restrictNormal_ideleSymbol L M, ideleSymbol_diagonal_eq_one S a]
  exact map_one (AlgEquiv.restrictNormalHom (F := K) (K₁ := M) L)
end GroundTheory.Global.CyclotomicSymbol
