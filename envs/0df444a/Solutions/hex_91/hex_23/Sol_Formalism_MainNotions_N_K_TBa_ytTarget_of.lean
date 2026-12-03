-- Prove2me | solution 1 for Formalism.MainNotions.N.K.TBa.ytTarget_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:58:16.964503+00:00
-- url     : https://prove2.me/submissions/272415be-1501-4ded-a3ce-162b601560c1

import Definitions.hex_f5.hex_13.Def_Formalism_AdmissibleDesigns_YtRepZero
import Definitions.hex_ce.hex_71.Def_Formalism_AdmissibleDesigns_YtTargetOf
import Theorems.hex_7f.hex_67.Thm_Formalism_MainNotions_N_K_TBa_msW_eq
import Theorems.hex_b1.hex_d5.Thm_Formalism_MainNotions_N_K_TBa_ytPsi_rec
import Theorems.hex_31.hex_a4.Thm_Formalism_MainNotions_N_K_TBa_jump_pi
import Theorems.hex_6b.hex_a5.Thm_Formalism_MainNotions_N_K_TBa_ytG_crys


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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.TBa
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.WeaklyAdmissibleFiltrations Formalism.NG Formalism.RepresentationBoundsCohomology.BR
open Formalism.MainNotions Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N.K.TB Formalism.MainNotions.N.KHf
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (π : D.nd.X i)
  (Dd : Formalism.RepresentationBoundsCohomology.ringDataObjects.RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (Formalism.MainNotions.N.RepresentationBoundsCohomology.blk D.R))
variable {i dc r Dd}
variable (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i)))
namespace Formalism.MainNotions.N.K.TBa
theorem _root_.solution (hfin : Module.Finite (D.nd.O i) Dd.R') (hF : TruncatedSeriesCountingIdentities.FontaineAtPlacesOverL i) (hG2 : TruncatedSeriesCountingIdentities.admG2 i r ρ π)
    {w : HeightOneSpectrum (𝓞 D.host.E)} (hw : w ∈ placesOver D.host.E (D.nd.l i))
    (hemb : YtEmbW i dc r Dd hw) (hc : MsContW i r hw)
    [∀ k, SMulCommClass Dd.R' (D.nd.O i) (blockRestrictedRepresentationType (Formalism.MainNotions.N.RepresentationBoundsCohomology.blk D.R) Dd.ρk k)] (c : Fin (D.R.t + 1)) :
    YtTarget i dc r π Dd hw c := by
  intro Cd
  haveI := hfin
  haveI := nzsd_R' i Dd
  have hMs : ∀ x, IsCrys (Br.PD D.loc D.nbr i w hw) (matRep (MsW i r hw x)) := fun x => by
    rw [msW_eq hw x]
    exact (hG2 w hw (TruncatedSeriesCountingIdentities.CoefExt.self i w hw)).2 x
  obtain ⟨m, xs, φ, hφ, heq⟩ := id hemb
  have hcrys : IsCrys (Br.PD D.loc D.nbr i w hw) (ytY hfin hemb hc).ρ ∧
      ∀ τ a, IsJumpV (Br.PD D.loc D.nbr i w hw) (ytY hfin hemb hc).ρ τ a →
        ∃ x, IsJumpV (Br.PD D.loc D.nbr i w hw) (matRep (MsW i r hw x)) τ a :=
    ytG_crys (hF := hF w hw (TruncatedSeriesCountingIdentities.CoefExt.self i w hw)) (Ms := MsW i r hw) (hMc := hc) (hMs := hMs)
      (xs := xs) (φ := φ) (hφ := hφ) (heq := heq) ..
  refine ⟨ytY hfin hemb hc, ?_, ytPsi_rec hfin hemb hc c Cd⟩
  unfold YtCrys
  refine ⟨hcrys.1, fun τ => ?_⟩
  intro a ha
  obtain ⟨x, hx⟩ := hcrys.2 τ a ha
  exact jump_pi (hF := hF) (hG2 := hG2) (hw := hw) (hc := hc) (x := x) (hx := hx)
end Formalism.MainNotions.N.K.TBa
