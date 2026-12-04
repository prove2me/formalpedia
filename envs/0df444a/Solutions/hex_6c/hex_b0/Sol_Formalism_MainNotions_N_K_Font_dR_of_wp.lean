-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Font.dR_of_wp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:12:57.232488+00:00
-- url     : https://prove2.me/submissions/ad6a2555-f1fc-434c-8d04-c9a3434b09a2

import Definitions.hex_8d.hex_f1.Def_Formalism_AdmissibleDesigns_MultVZeroOfSubsingleton
import Definitions.hex_7c.hex_bc.Def_Formalism_AdmissibleDesigns_LocCont
import Definitions.hex_0b.hex_78.Def_Formalism_AdmissibleDesigns_MsContW
import Definitions.hex_16.hex_5b.Def_Formalism_AdmissibleDesigns_IsDROfWpIso
import Theorems.hex_22.hex_c7.Thm_Formalism_MainNotions_N_K_Font_wp_font
import Theorems.hex_78.hex_db.Thm_Formalism_MainNotions_N_KOrb_loc_cont
import Theorems.hex_91.hex_56.Thm_Formalism_MainNotions_N_KOrb_wpO_cont
import Theorems.hex_05.hex_6b.Thm_Formalism_MainNotions_N_K_Font_dR_of_mat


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
set_option synthInstance.maxHeartbeats 400000
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Font
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KHf Formalism.MainNotions.N.KDim NumberField IsDedekindDomain Formalism.NG Formalism.BasicNotions
variable {D : D7} (i : D.nd.Loc)
  (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
namespace Formalism.MainNotions.N.K.Font
theorem _root_.solution (hF : TruncatedSeriesCountingIdentities.FontaineAtPlacesOverL i) (hG2 : TruncatedSeriesCountingIdentities.admG2 i r ρ π) (hDec : TruncatedSeriesCountingIdentities.SemisimpleDecomposition i r ρ π)
    (hCont : TruncatedSeriesCountingIdentities.FamilyContinuous i r) (hρ : Continuous fun g => rhoO D.nd i ρ π g)
    {w : HeightOneSpectrum (𝓞 D.host.E)} (hw : w ∈ placesOver D.host.E (D.nd.l i))
    {V : Type} [AddCommGroup V] [Module (Br.LL D.nbr i w hw) V] [Module ℚ_[D.nd.l i] V]
    [IsScalarTower ℚ_[D.nd.l i] (Br.LL D.nbr i w hw) V]
    (ρ' : Representation (Br.LL D.nbr i w hw) (Br.G D.nbr i w hw) V)
    (e : V ≃ₗ[Br.LL D.nbr i w hw] (Fin D.R.r → Br.LL D.nbr i w hw))
    (he : ∀ g x, e (ρ' g x) = matRep (Br.loc D.nbr i w hw (WpO D.nd i ρ π)) g (e x)) :
    IsDR (Br.PD D.loc D.nbr i w hw) ρ' := by
  have hWc : Continuous ⇑(Br.loc D.nbr i w hw (WpO D.nd i ρ π)) :=
    KOrb.loc_cont i hw _ (KOrb.wpO_cont i ρ π hρ)
  have hcr := (wp_font i r ρ π hF hG2 hDec hCont hρ hw).1
  have hdr := (hF _ hw (TruncatedSeriesCountingIdentities.CoefExt.self i w hw)).2.2.2
    (TBa.matG (fun _ : Unit => Br.loc D.nbr i w hw (WpO D.nd i ρ π)) (fun _ => hWc) ()) hcr
  exact dR_of_mat _ _ _ e he hdr
end Formalism.MainNotions.N.K.Font
