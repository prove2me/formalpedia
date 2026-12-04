-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.surj_of_card_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:37:16.969565+00:00
-- url     : https://prove2.me/submissions/72991325-f681-4c14-990a-85bf2f8af59a

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_cd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoordsStatement
import Definitions.hex_27.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFunctionalChartLastStepClasses
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_37.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ActsBySameIntegerStatement
import Definitions.hex_e0.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalDualEqAddSpanStatement
import Definitions.hex_76.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryCarryDualStatement
import Definitions.hex_61.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroLevelTypePrimeOrientationFramesFunctiona
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC
namespace GlobalTheory.Mem.Col2.TC
theorem _root_.solution {M A : Type} [AddCommGroup M] [AddCommGroup A] {T : ℕ} (hT : T.Prime) (hA : Nat.card A = T)
    (f : M →+ A) {m : M} (hm : f m ≠ 0) : Function.Surjective f := by
  haveI : Fact (Nat.card A).Prime := ⟨hA ▸ hT⟩
  rcases AddSubgroup.eq_bot_or_eq_top_of_prime_card f.range with h | h
  · exact absurd ((AddSubgroup.eq_bot_iff_forall _).1 h _ ⟨m, rfl⟩) hm
  · exact AddMonoidHom.range_eq_top.1 h
end GlobalTheory.Mem.Col2.TC
