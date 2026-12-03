-- Prove2me | solution 1 for Formalism.MainNotions.N.KTate.dimV_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:49:42.887154+00:00
-- url     : https://prove2.me/submissions/fab22c99-a5eb-4a7d-b5b6-b084dafd3a55

import Definitions.hex_c1.hex_3a.Def_Formalism_AdmissibleDesigns_MemImageOfTensorSum
import Definitions.hex_cd.hex_be.Def_Formalism_AdmissibleDesigns_CohomZeroEquivContinuous
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_ab.hex_30.Def_Formalism_AdmissibleDesigns_EKSymmCont
import Definitions.hex_32.hex_49.Def_Formalism_AdmissibleDesigns_MemIntegralSpanIffImage
import Theorems.hex_b8.hex_80.Thm_Formalism_MainNotions_N_KTate_finrank_H1fV_congr
import Theorems.hex_4d.hex_25.Thm_Formalism_MainNotions_N_T2_litGoodO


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
open Classical Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.NG
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KTate
open Formalism.MainNotions.N.KHf
open Formalism.MainNotions Formalism.MainNotions.N Formalism.RepresentationBoundsCohomology.SF NumberField IsDedekindDomain
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData)
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  (Dd : RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))
  [∀ k, SMulCommClass Dd.R' (D.nd.O i) (blockRestrictedRepresentationType (RepresentationBoundsCohomology.blk D.R) Dd.ρk k)]
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
namespace Formalism.MainNotions.N.KTate
theorem _root_.solution (l : K.Col i dc) (h : IsoV i dc Dd ρ π l) : DimV i dc Dd ρ π l := by
  obtain ⟨f, hf⟩ := h
  have hn := KDim.col_over i dc l
  obtain ⟨-, -, -, htop, -⟩ := Formalism.MainNotions.N.T2.litGoodO (D.nd.l i) (D.nbr i _ hn).LL
  haveI := htop
  exact finrank_H1fV_congr (Br.PD D.loc D.nbr i _ hn) _ _ f
    (IsModuleTopology.continuous_of_linearMap f.toLinearMap)
    (IsModuleTopology.continuous_of_linearMap f.symm.toLinearMap) hf
end Formalism.MainNotions.N.KTate
