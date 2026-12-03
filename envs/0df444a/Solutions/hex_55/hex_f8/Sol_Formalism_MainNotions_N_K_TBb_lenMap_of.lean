-- Prove2me | solution 1 for Formalism.MainNotions.N.K.TBb.lenMap_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T19:01:28.033722+00:00
-- url     : https://prove2.me/submissions/519b66b9-7e03-474e-869e-f669bceee1ab

import Definitions.hex_b4.hex_15.Def_Formalism_AdmissibleDesigns_URepApply
import Definitions.hex_22.hex_d2.Def_Formalism_AdmissibleDesigns_TrivialBoundGeneral
import Definitions.hex_3b.hex_d5.Def_Formalism_AdmissibleDesigns_CycMatchRec
import Definitions.hex_ee.hex_e9.Def_Formalism_AdmissibleDesigns_TrivialBoundTargetOfPsi
import Theorems.hex_1d.hex_0c.Thm_P2M_Formalism_MainNotions_N_K_TBb_eW_inert__bff64bc69cb9
import Theorems.hex_c7.hex_1a.Thm_Formalism_MainNotions_N_Br_PD_p
import Theorems.hex_18.hex_68.Thm_Formalism_MainNotions_N_K_TB_eW_inert
import Theorems.hex_28.hex_18.Thm_Formalism_MainNotions_N_K_TB_eW_symm_cont
import Theorems.hex_24.hex_4c.Thm_Formalism_MainNotions_N_K_TBb_hB_bot
import Theorems.hex_57.hex_cb.Thm_Formalism_MainNotions_N_K_TBb_hB_zero
import Theorems.hex_df.hex_4e.Thm_Formalism_MainNotions_N_K_TBb_hW_bot
import Theorems.hex_7d.hex_57.Thm_Formalism_MainNotions_N_K_TBb_hW_zero
import Theorems.hex_38.hex_d8.Thm_Formalism_MainNotions_N_K_TBb_lenMap_gen
import Theorems.hex_ff.hex_16.Thm_Formalism_MainNotions_N_K_TBb_trivial_bound_general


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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.TBb
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.WeaklyAdmissibleFiltrations Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.MainNotions.N.K.TB
open Formalism.MainNotions Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N.K.ShaT
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData RingDef)
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (π : D.nd.X i)
  (Dd : RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))
  [∀ k, SMulCommClass Dd.R' (D.nd.O i) (blockRestrictedRepresentationType (RepresentationBoundsCohomology.blk D.R) Dd.ρk k)]
set_option maxHeartbeats 1000000
namespace Formalism.MainNotions.N.K.TBb
theorem _root_.solution (cB : ℕ) (hTB : TrivialBoundAtRows i dc r π cB) {w : HeightOneSpectrum (𝓞 D.host.E)}
    (hw : w ∈ placesOver D.host.E (D.nd.l i)) (hwrow : w ∈ dc.row) (c : Fin (D.R.t + 1)) (hc : 1 ≤ (c : ℕ))
    (Cd : CoefDict (Br.PD D.loc D.nbr i w hw) ↥(TruncatedSeriesCountingIdentities.CoefExt.self i w hw).LL.1 ↥(OL (TruncatedSeriesCountingIdentities.CoefExt.self i w hw).LL)
      (selfO i hw) (Mc i Dd c) Dd.r Dd.χ (Dw i dc (idx i dc w)) (eW i dc hw) ((c : ℕ) - 1)) :
    LenMap (Br.PD D.loc D.nbr i w hw) (selfO i hw) (Qcore i dc Dd c (idx i dc w) cB) Cd.Ce cB := by
  have hT := hTB w hw hwrow
  have het : (c : ℕ) - 1 < D.R.t := by
    have := c.2
    omega
  have h2 := trivial_bound_general hT het Cd.Ce
  have hp : (Br.PD D.loc D.nbr i w hw).p = D.nd.l i := Br.PD_p D.loc D.nbr i w hw
  refine lenMap_gen Cd (eW_symm_cont i dc hw) hp ?_ ?_
  · intro z hz hF
    unfold Fc at hF
    split_ifs at hF with h1
    · exact hW_zero Cd (eW_symm_cont i dc hw) (h2.2 (by omega)) (fun h hh => eW_inert' i dc hw h hh) z hz hF
    · exact hW_bot Cd z hz hF
  · intro z hz hH
    unfold Fc
    split_ifs with h1
    · exact hB_zero Cd (eW_symm_cont i dc hw) (h2.2 (by omega)) (eW_inert i dc hw) z hz hH
    · exact hB_bot Cd (eW_symm_cont i dc hw) (h2.1 (by omega)) z hz hH
end Formalism.MainNotions.N.K.TBb
