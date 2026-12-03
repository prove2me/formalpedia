-- Prove2me | solution 1 for Formalism.MainNotions.N.KRowA.locC_du_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:57:50.762003+00:00
-- url     : https://prove2.me/submissions/71636422-6734-4f89-b3f1-23e7266c0c79

import Definitions.hex_d3.hex_54.Def_Formalism_AdmissibleDesigns_IdempotentPartRepresentationAt
import Definitions.hex_74.hex_b5.Def_Formalism_AdmissibleDesigns_IdempotentPartFiniteAndFree
import Definitions.hex_76.hex_00.Def_Formalism_AdmissibleDesigns_PiEquiv2
import Definitions.hex_6a.hex_ad.Def_Formalism_AdmissibleDesigns_RowLatticeFiniteFree
import Theorems.hex_2c.hex_6e.Thm_Formalism_MainNotions_N_KRowA_rDuO_cont
import Theorems.hex_3b.hex_7c.Thm_Formalism_MainNotions_N_Br_iota_cont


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
set_option linter.style.haveILetI false
open Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KRowA
open Formalism.MainNotions.N.KHf Module Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.RepresentationBoundsCohomology.FIN Formalism.NG Formalism.RepresentationBoundsCohomology.BR
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData RingDef)
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
namespace Formalism.MainNotions.N.KRowA
theorem _root_.solution (hc : TruncatedSeriesCountingIdentities.FamilyContinuous i r) {w : HeightOneSpectrum (𝓞 D.host.E)}
    (hw : w ∈ placesOver D.host.E (D.nd.l i)) (C : TruncatedSeriesCountingIdentities.CoefExt D i w hw) (x : D.nd.X i) :
    Continuous ⇑(TruncatedSeriesCountingIdentities.locC C (rDuO D.nd i r x)) := by
  have hinc : Continuous (TruncatedSeriesCountingIdentities.CoefExt.inc C) :=
    continuous_induced_rng.2 (by exact continuous_subtype_val)
  have h1 : Continuous fun g : Br.G D.nbr i w hw =>
      rDuO D.nd i r x ((Br.iota D.nbr i w hw g : _) : GE D.nd) :=
    (rDuO_cont i r hc x).comp (continuous_subtype_val.comp (Br.iota_cont D.nbr i w hw))
  exact ((h1.matrix_map (D.nbr i w hw).eO_cont).matrix_map continuous_subtype_val).matrix_map hinc
end Formalism.MainNotions.N.KRowA
