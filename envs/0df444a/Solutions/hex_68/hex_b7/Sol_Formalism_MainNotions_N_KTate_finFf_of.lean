-- Prove2me | solution 1 for Formalism.MainNotions.N.KTate.finFf_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:51:18.906251+00:00
-- url     : https://prove2.me/submissions/276a12ec-0d9c-4c07-9f63-1a31c81da24e

import Definitions.hex_c1.hex_3a.Def_Formalism_AdmissibleDesigns_MemImageOfTensorSum
import Definitions.hex_cd.hex_be.Def_Formalism_AdmissibleDesigns_CohomZeroEquivContinuous
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_ab.hex_30.Def_Formalism_AdmissibleDesigns_EKSymmCont
import Definitions.hex_32.hex_49.Def_Formalism_AdmissibleDesigns_MemIntegralSpanIffImage
import Theorems.hex_5c.hex_c3.Thm_Formalism_MainNotions_N_KTate_finite_FfG
import Theorems.hex_00.hex_8c.Thm_Formalism_MainNotions_N_KTate_iLr_basis
import Theorems.hex_5f.hex_be.Thm_Formalism_MainNotions_N_KTate_iLr_inj
import Theorems.hex_1e.hex_4f.Thm_Formalism_MainNotions_N_KFin_iL_equiv
import Theorems.hex_8d.hex_cf.Thm_Formalism_MainNotions_N_KHf_fZ_pos
import Theorems.hex_55.hex_19.Thm_P2M_Formalism_MainNotions_N_Br___bijective_afb8fdf27d2e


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
namespace Formalism.MainNotions.N.KTate
theorem _root_.solution (hFin : LargeLevelLemmas.tateH1FinitenessAtPlacesOver i) (l : K.Col i dc) (hO : KHf.OrbC i dc (KFin.ρV i dc Dd l)) :
    KFin.FinFf i dc Dd l := by
  have hn := KDim.col_over i dc l
  show Module.Finite (D.nd.O i) ↥(KFin.FfG (KFin.ρL i dc Dd l) (KFin.iLr i Dd)
    (KHf.fZ i dc (K.colIdx i dc l) (KFin.ρV i dc Dd l)))
  rw [KHf.fZ_pos i dc _ hn]
  exact finite_FfG (eK (D.nbr i _ hn)) (Br.PD D.loc D.nbr i _ hn) (D.nbr i _ hn).eO
    (fun c => (Br.toLLK_alg (D.nbr i _ hn) c).symm) (bVr i Dd) (bLr i Dd) (KFin.iLr i Dd) (iLr_basis i Dd)
    (KFin.ρV i dc Dd l) (Br.iota D.nbr i _ hn) (hO hn) (KFin.ρL i dc Dd l) (KFin.iL_equiv i dc Dd l)
    (Br.ι_bijective (D.nbr i _ hn)).2 (iLr_inj i Dd)
    (hFin _ hn (TruncatedSeriesCountingIdentities.CoefExt.self i _ hn) _ _)
end Formalism.MainNotions.N.KTate
