-- Prove2me | solution 1 for Formalism.IndefR.PHeisFC.Phi_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:10:47.340943+00:00
-- url     : https://prove2.me/submissions/d396fad2-8721-4011-8bad-a4729fdabdd1

import Definitions.hex_3a.hex_48.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFCA
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Theorems.hex_75.hex_84.Thm_Formalism_IndefR_PHeisFC_cE_tmul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Heis
  IsDedekindDomain NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.PHeisFC
variable {D : D7}
namespace Formalism.IndefR.PHeisFC
theorem _root_.solution (V W : HSp D) (e : Matrix (Fin V.rank) (Fin W.rank) D.host.E) (i j k) :
    Phi V W (e.map (incA D)) i j k = algebraMap D.host.F (AF D.host.F) ((Module.finBasis D.host.F D.host.E).repr (e i j) k) := by
  exact cE_tmul (e i j) k
end Formalism.IndefR.PHeisFC
