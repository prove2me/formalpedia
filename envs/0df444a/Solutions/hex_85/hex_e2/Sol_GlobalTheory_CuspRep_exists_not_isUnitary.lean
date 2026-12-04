-- Prove2me | solution 1 for GlobalTheory.CuspRep.exists_not_isUnitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:03:05.266838+00:00
-- url     : https://prove2.me/submissions/7dbd88d0-05d5-4d50-b955-e7b641731d2f

import Mathlib
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_01.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinGLMemOfPow
import Definitions.hex_92.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharExponentOfInfinityType
import Definitions.hex_9a.hex_8a.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLEntireAndNonzeroAtOne
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Theorems.hex_fd.hex_c8.Thm_GlobalTheory_CuspRep_CG_IsUnitary_not_twist_absPow
import Theorems.hex_70.hex_6c.Thm_GlobalTheory_Mem_Chr_CharModel_absChar_isAbsPow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CuspRep
theorem _root_.solution : ∃ σ : CG E 1, ¬ σ.IsUnitary :=
  ⟨_, (default : CGu E 1).2.not_twist_absPow le_rfl
    (ν := ⟨GlobalTheory.Mem.Chr.CharModel.absHom E 1, (GlobalTheory.Mem.Chr.CharModel.absChar E 1).2⟩)
    (GlobalTheory.Mem.Chr.CharModel.absChar_isAbsPow (F := E) 1) one_ne_zero⟩
end GlobalTheory.CuspRep
