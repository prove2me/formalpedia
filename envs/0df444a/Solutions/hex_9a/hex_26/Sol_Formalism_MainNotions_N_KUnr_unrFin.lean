-- Prove2me | solution 1 for Formalism.MainNotions.N.KUnr.unrFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:50:22.273941+00:00
-- url     : https://prove2.me/submissions/c8a74fd7-f95f-4d85-a37d-d62e6016fec2

import Definitions.hex_da.hex_37.Def_Formalism_AdmissibleDesigns_ExistsUnrDec
import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_95.hex_4b.Def_Formalism_AdmissibleDesigns_LocRepTriv
import Theorems.hex_b3.hex_5d.Thm_Formalism_MainNotions_N_KUnr_unrFinIn
import Theorems.hex_fb.hex_38.Thm_Formalism_MainNotions_N_KFin_unrFin
import Theorems.hex_70.hex_47.Thm_Formalism_MainNotions_N_KUnr_unrHom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KUnr
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) (δO : D.nd.O i)
namespace Formalism.MainNotions.N.KUnr
theorem _root_.solution (hA : EmbeddingTypes.UnramifiedTrivialH1f i dc) : KHf.UnrFin i dc δO (KFin.uz i dc δO) :=
  KFin.unrFin i dc δO (unrHom i dc) (unrFinIn i dc δO hA)
end Formalism.MainNotions.N.KUnr
