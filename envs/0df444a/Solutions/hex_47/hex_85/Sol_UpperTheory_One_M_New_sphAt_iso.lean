-- Prove2me | solution 1 for UpperTheory.One.M.New.sphAt_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:52:19.580602+00:00
-- url     : https://prove2.me/submissions/f5f0bdc2-cf90-4708-af13-ba57a3768db6

import Definitions.hex_65.hex_f7.Def_Development_AutomorphicArithmetic_Foundations_UnitarySphericalFixing_SatakeParameters_SwOn
import Definitions.hex_6f.hex_50.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_IsRecTOfIsRec
import Definitions.hex_43.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAutomorphicSideEmptyLocal
import Definitions.hex_9d.hex_d6.Def_Development_AutomorphicArithmetic_Foundations_UnitarySphericalFixing_SatakeParameters_GoodAUIso
import Theorems.hex_dd.hex_27.Thm_UpperTheory_One_M_goodAU_iso
import Theorems.hex_11.hex_0d.Thm_GlobalTheory_AutQuot_sphAt_iso
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host GlobalTheory.HeightCounting NumberField IsDedekindDomain
open UpperTheory.Zero.LLC
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.One UpperTheory.One.M
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
open UpperTheory.One.M.New
namespace UpperTheory.One.M.New
theorem _root_.solution {π π' : NG.AutRep L n} (h : π.Iso π') {v} (hs : SphAtG π v) : SphAtG π' v :=
  ⟨GlobalTheory.AutQuot.sphAt_iso h hs.1, fun hv => goodAU_iso h (hs.2 hv)⟩
end UpperTheory.One.M.New
