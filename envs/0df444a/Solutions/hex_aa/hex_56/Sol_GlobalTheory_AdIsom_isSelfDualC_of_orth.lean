-- Prove2me | solution 1 for GlobalTheory.AdIsom.isSelfDualC_of_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:17:05.287492+00:00
-- url     : https://prove2.me/submissions/636df47a-7390-42ab-9c4f-449e385d7f69

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_94.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGLOfIsVecBasisAt
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_e0.hex_fc.Thm_GlobalTheory_AdIsom_isSelfDualC_lat
import Theorems.hex_a8.hex_09.Thm_GlobalTheory_AdIsom_unimod_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Lev Formalism.IndefR.Links
open Formalism.IndefR.Datum (IsSelfDualC)
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.AdIsom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents
open GlobalTheory.StdFrames hiding OA
open GlobalTheory.IdemSupport (cP cO)
open GlobalTheory.NormSum.AdLattice (lat)
variable {D : D7}
namespace GlobalTheory.AdIsom
theorem _root_.solution {V : HSp D} {β : GL (Fin V.rank) (EAf D)} (h : gramOf V β = 1) : IsSelfDualC V (lat β) :=
  isSelfDualC_lat (h ▸ unimod_one)
end GlobalTheory.AdIsom
