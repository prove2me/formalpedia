-- Prove2me | solution 1 for Formalism.MainNotions.EmbeddingTypes.admissible_length_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T09:49:22.434377+00:00
-- url     : https://prove2.me/submissions/3b413088-228b-4015-8f49-1772aaa029ce

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted
import Theorems.hex_f7.hex_de.Thm_Formalism_MainNotions_EmbeddingTypes_lenRowSplit_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Module Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.EmbeddingTypes
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Classical
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i) (dc : Formalism.MainNotions.TruncatedSeriesCountingIdentities.Decl D i)
namespace Formalism.MainNotions.EmbeddingTypes
theorem _root_.solution (hdecl : RowsAreConj i dc) (e' : ℕ)
    (c0 : HeightOneSpectrum (𝓞 D.host.E) → ℕ)
    (hrow : ∀ u ∈ dc.col, ∀ (w : HeightOneSpectrum (𝓞 D.host.E))
      (hw : w ∈ placesOver D.host.E (D.nd.l i)), IsConjPl D.host u w →
      ∀ C : Formalism.MainNotions.TruncatedSeriesCountingIdentities.CoefExt D i w hw, C.IsGood →
      RowAt (Br.PD D.loc D.nbr i w hw) (O := ↥(OL C.LL))
        (fun x : D.nd.X i => ⇑(Formalism.MainNotions.TruncatedSeriesCountingIdentities.locC C (rDuO D.nd i r x)))
        ⇑(Formalism.MainNotions.TruncatedSeriesCountingIdentities.locC C (T2O D.nd i ρ π)) (rowNum e' c0 u)) :
    Formalism.MainNotions.TruncatedSeriesCountingIdentities.LengthBoundAtPlaces i r ρ π dc (lenRowSplit i dc e' c0) := by
  intro w hw hwr C hC
  obtain ⟨u, hu, huw⟩ := (hdecl w).mp hwr
  rw [lenRowSplit_eq i dc e' c0 hu huw]
  exact hrow u hu w hw huw C hC
end Formalism.MainNotions.EmbeddingTypes
