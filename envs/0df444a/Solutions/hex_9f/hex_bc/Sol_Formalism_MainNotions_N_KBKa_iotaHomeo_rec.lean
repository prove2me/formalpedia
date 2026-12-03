-- Prove2me | solution 1 for Formalism.MainNotions.N.KBKa.iotaHomeo_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:43:13.20717+00:00
-- url     : https://prove2.me/submissions/5650e83d-9b2a-4347-8007-6f5fb396f598

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_fe.hex_93.Def_Formalism_AdmissibleDesigns_SelfGood
import Definitions.hex_28.hex_84.Def_Formalism_AdmissibleDesigns_CoboundaryMemFiniteClasses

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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KBKa
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N.KHf ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.BasicNotions.Loc
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
namespace Formalism.MainNotions.N.KBKa
theorem _root_.solution {w : ℕ} (hn : K.plOf i dc w ∈ placesOver D.host.E (D.nd.l i)) :
    IotaHomeo (Br.iota D.nbr i _ hn) :=
  ⟨Br.ιHomeo (D.nbr i _ hn), fun _ => rfl⟩
end Formalism.MainNotions.N.KBKa
