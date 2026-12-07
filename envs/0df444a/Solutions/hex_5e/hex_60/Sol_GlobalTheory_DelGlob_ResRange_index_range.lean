-- Prove2me | solution 1 for GlobalTheory.DelGlob.ResRange.index_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:05:57.2408+00:00
-- url     : https://prove2.me/submissions/4de2c7b3-7fb5-4470-8f2d-2450b7a2159c

import Mathlib
import Definitions.hex_06.hex_57.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsRealisesNeOne
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_02.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResGRangeSpec
import Theorems.hex_89.hex_72.Thm_GlobalTheory_DelGlob_ResRange_stabilizer_eq
import Theorems.hex_70.hex_36.Thm_GlobalTheory_DelGlob_ResRange_orbit_eq_univ
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.DelEps GlobalTheory.DelGlob
open GroundTheory.Global (HeckeCharacter localAdelicChar)
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.DelGlob GlobalTheory.DelGlob.ResRange
variable (Ω K L : Type) [Field Ω] [Field K] [NumberField K] [Algebra K Ω] [IsAlgClosure K Ω]
  [Field L] [NumberField L] [Algebra L Ω] [Algebra K L] [IsScalarTower K L Ω]
attribute [local instance] embAction
namespace GlobalTheory.DelGlob.ResRange
theorem _root_.solution : (resG K L Ω).range.index = Module.finrank K L := by
  haveI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  rw [← stabilizer_eq, MulAction.index_stabilizer, orbit_eq_univ Ω K L, Set.ncard_univ,
    Nat.card_eq_fintype_card, AlgHom.card]
end GlobalTheory.DelGlob.ResRange
