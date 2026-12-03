-- Prove2me | solution 1 for Formalism.MainNotions.N.K.StD.unramified_input_of_admitted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T19:13:32.872064+00:00
-- url     : https://prove2.me/submissions/9b9a0d5e-d89e-45a8-af26-7ce2e5b504e9

import Definitions.hex_32.hex_7d.Def_Formalism_AdmissibleDesigns_RowDROfWpIso
import Definitions.hex_3c.hex_7d.Def_Formalism_AdmissibleDesigns_RhoContOf
import Definitions.hex_0b.hex_25.Def_Formalism_AdmissibleDesigns_RowTopOf
import Definitions.hex_95.hex_4b.Def_Formalism_AdmissibleDesigns_LocRepTriv
import Definitions.hex_04.hex_08.Def_Formalism_AdmissibleDesigns_UnramifiedInputOfAdmitted

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core] [hH0Fin : Fact Formalism.MainNotions.N.K.H0.FinCore]
noncomputable section
open Finset Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.StD
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) (δO : D.nd.O i)
namespace Formalism.MainNotions.N.K.StD
theorem _root_.solution (h : EmbeddingTypes.UnramifiedTrivialH1f i dc) : UnrIn i dc := by
  intro w hw hc
  have h2 := h w hw hc (TruncatedSeriesCountingIdentities.CoefExt.self i w hw)
  unfold UnrTriv at h2
  first
  | exact h2.ge
  | exact h2.symm.le
  | exact le_of_eq h2.symm
  | (rw [h2])
end Formalism.MainNotions.N.K.StD
