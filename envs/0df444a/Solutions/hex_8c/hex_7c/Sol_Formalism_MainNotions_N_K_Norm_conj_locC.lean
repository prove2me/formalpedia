-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Norm.conj_locC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:40:57.774131+00:00
-- url     : https://prove2.me/submissions/b1682a40-4757-4dbd-ab3a-6ece6746bd1f

import Definitions.hex_b7.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingDataOfIdempotents
import Definitions.hex_ed.hex_8f.Def_Formalism_AdmissibleDesigns_InvariantsEqBotIff
import Definitions.hex_58.hex_41.Def_Formalism_AdmissibleDesigns_GlobalIndexTheoremPlacesOfRNAdm
import Theorems.hex_68.hex_6a.Thm_P2M_Formalism_MainNotions_N_K_Norm_IsConjM_congr__f0754f6399d0
import Theorems.hex_e2.hex_cb.Thm_Formalism_MainNotions_N_K_Norm_locC_eq
import Theorems.hex_d9.hex_11.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Norm
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
open Classical
variable {w : HeightOneSpectrum (𝓞 D.host.E)} {hw : w ∈ placesOver D.host.E (D.nd.l i)}
namespace Formalism.MainNotions.N.K.Norm
theorem _root_.solution (C : TruncatedSeriesCountingIdentities.CoefExt D i w hw) {k : ℕ} {M M' : GE D.nd →* Matrix (Fin k) (Fin k) (D.nd.O i)}
    (h : IsConjM (fun g => (M g).map (toK D.nd i)) (fun g => (M' g).map (toK D.nd i))) :
    IsConjM ⇑(TruncatedSeriesCountingIdentities.locC C M) ⇑(TruncatedSeriesCountingIdentities.locC C M') :=
  ((h.map (C.inc.comp (Br.toLLK (D.nbr i w hw)))).comp
    (fun g => decS D.nd w (Br.ι (D.nbr i w hw) g))).congr' (fun g => (locC_eq i C M g).symm)
    (fun g => (locC_eq i C M' g).symm)
end Formalism.MainNotions.N.K.Norm
