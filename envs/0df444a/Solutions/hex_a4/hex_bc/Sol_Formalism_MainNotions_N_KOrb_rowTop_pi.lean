-- Prove2me | solution 1 for Formalism.MainNotions.N.KOrb.rowTop_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:50:54.965277+00:00
-- url     : https://prove2.me/submissions/dfc425c7-6e5a-4750-a08c-9e9ae8b6b0e7

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_e7.hex_33.Def_Formalism_AdmissibleDesigns_ExistsWildInertiaCyclotomicGenerator
import Definitions.hex_28.hex_84.Def_Formalism_AdmissibleDesigns_CoboundaryMemFiniteClasses
import Definitions.hex_6a.hex_fc.Def_Formalism_AdmissibleDesigns_FgTopContinuousLinearMap
import Definitions.hex_91.hex_5c.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_GlobAlgGoodO
import Definitions.hex_ab.hex_30.Def_Formalism_AdmissibleDesigns_EKSymmCont
import Theorems.hex_45.hex_02.Thm_Formalism_MainNotions_N_KOrb_iotaHomeo
import Theorems.hex_3c.hex_04.Thm_Formalism_MainNotions_N_KOrb_topMatch_pi
import Theorems.hex_d2.hex_a5.Thm_Formalism_MainNotions_N_KOrb_cont_of_tr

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
set_option linter.style.haveILetI false
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KOrb
open Module Formalism.MainNotions.N.KHf Formalism.NG
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain
namespace Formalism.MainNotions.N.KOrb
theorem _root_.solution {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) {w : ℕ}
    (hn : K.plOf i dc w ∈ placesOver D.host.E (D.nd.l i)) (n : Type) [Finite n] :
    letI := K.Topo.fracTopology (D.nd.O i)
    ∀ c : ↥(Γn i dc w) → (n → FractionRing (D.nd.O i)),
      Continuous (fun g => (show TrV (eK (D.nbr i _ hn)) (n → FractionRing (D.nd.O i)) from
        c (Br.iota D.nbr i _ hn g))) → Continuous c := by
  letI := K.Topo.fracTopology (D.nd.O i)
  intro c hc
  exact cont_of_tr (eK (D.nbr i _ hn)) (Br.iota D.nbr i _ hn) (iotaHomeo i hn) (topMatch_pi i hn n) c hc
end Formalism.MainNotions.N.KOrb
