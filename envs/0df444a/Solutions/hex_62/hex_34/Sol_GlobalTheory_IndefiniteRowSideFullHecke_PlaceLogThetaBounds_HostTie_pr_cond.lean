-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds.HostTie.pr_cond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:28:28.717879+00:00
-- url     : https://prove2.me/submissions/dff7ac3f-20a8-4942-9d1e-0e28d2c9592d

import Mathlib
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_e5.hex_52.Def_Formalism_LocalToGlobal_Divisibility_DivisionHeightBoundStatement
import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_d5.hex_72.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TopPlaceLogTheta
import Theorems.hex_11.hex_fc.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PlaceLogThetaBounds_HostTie_cond_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
open Formalism.LatticeIndexTer (ph)
variable {D : D7} (N : NumDatum) {X : Fields} (s : Seam D X) (Pr : Primes X)
variable {N s Pr}
namespace GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds
namespace HostTie
theorem _root_.solution (h : HostTie N s Pr) : Pr.cond = D.host.condN :=
  h.2.2.2.2.2.2.2.2.2.2.2.1.trans h.cond_eq
end HostTie
end GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds
