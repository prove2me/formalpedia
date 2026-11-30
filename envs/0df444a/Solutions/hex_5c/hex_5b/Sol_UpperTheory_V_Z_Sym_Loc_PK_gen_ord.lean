-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.PK.gen_ord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:48:25.04232+00:00
-- url     : https://prove2.me/submissions/8e87f4af-355d-442f-b4c6-40613b74468c

import Definitions.hex_3f.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_FixedPointCriteria_Cond
import Definitions.hex_03.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsFixPOrderPowIffLeAndAssocPow
import Definitions.hex_1b.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsUnitSmulOrderOfMemGs
import Definitions.hex_cd.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_OrderLevelInjectiveOfSmulEq
import Definitions.hex_62.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_NcardUnitTranslatesOrderEqRelIndex
import Definitions.hex_cb.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_FixedPointCriteria_FixMlIff
import Theorems.hex_92.hex_e6.Thm_UpperTheory_V_Z_Sym_Loc_PK_Gen1_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.PK
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {τ : K}
namespace UpperTheory.V.Z.Sym.Loc.PK
theorem _root_.solution {y : Etau K τ} (hy : IsIntegral O y) : PS.Gen O τ (Ord O y) 1 := by
  refine ⟨Submodule.subset_span (by simp), fun w hw => ?_⟩
  have hle : Submodule.span O ({1, y} : Set (Etau K τ)) ≤
      Subalgebra.toSubmodule (integralClosure O (Etau K τ)) := by
    rw [Submodule.span_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    simp only [SetLike.mem_coe, Subalgebra.mem_toSubmodule, mem_integralClosure_iff]
    rcases hz with rfl | rfl
    · exact isIntegral_one
    · exact hy
  have hw' := hle hw
  simp only [Subalgebra.mem_toSubmodule, mem_integralClosure_iff] at hw'
  simpa using hw'
end UpperTheory.V.Z.Sym.Loc.PK
