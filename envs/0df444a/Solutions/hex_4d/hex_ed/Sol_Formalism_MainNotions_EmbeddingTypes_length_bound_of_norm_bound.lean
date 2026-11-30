-- Prove2me | solution 1 for Formalism.MainNotions.EmbeddingTypes.length_bound_of_norm_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:03:49.653473+00:00
-- url     : https://prove2.me/submissions/3be27258-6124-465f-8210-35dd60b3f8fd

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted
import Theorems.hex_83.hex_cb.Thm_Formalism_MainNotions_EmbeddingTypes_length_bound_of_theorem
import Theorems.hex_46.hex_28.Thm_Formalism_MainNotions_EmbeddingTypes_admissible_length_of_local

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
    (c0 : HeightOneSpectrum (𝓞 D.host.E) → ℕ) (cB : ℕ)
    (hN5 : Formalism.MainNotions.LargeLevelLemmas.GlobalIndexTheoremPlaces i r ρ π dc (lenRowSplit i dc e' c0) (fun _ => e') cB)
    (hJ : ∀ u (hu : u ∈ dc.col), Br.jW D.loc D.nbr i u ((dc.cover u).1 (Or.inr hu)) ρ π ≤
      locDeg D.host.E u * D.R.m)
    (hrow : ∀ u ∈ dc.col, ∀ (w : HeightOneSpectrum (𝓞 D.host.E))
      (hw : w ∈ placesOver D.host.E (D.nd.l i)), IsConjPl D.host u w →
      ∀ C : Formalism.MainNotions.TruncatedSeriesCountingIdentities.CoefExt D i w hw, C.IsGood →
      RowAt (Br.PD D.loc D.nbr i w hw) (O := ↥(OL C.LL))
        (fun x : D.nd.X i => ⇑(Formalism.MainNotions.TruncatedSeriesCountingIdentities.locC C (rDuO D.nd i r x)))
        ⇑(Formalism.MainNotions.TruncatedSeriesCountingIdentities.locC C (T2O D.nd i ρ π)) (rowNum e' c0 u))
    (hlift : Formalism.MainNotions.TruncatedSeriesCountingIdentities.LiftExponentAtPlaces i r dc (fun _ => e')) (hTB : Formalism.MainNotions.TruncatedSeriesCountingIdentities.admTB i r π cB)
    (hg0 : D.nd.l i ≠ D.host.g 0) (hg1 : D.nd.l i ≠ D.host.g 1) (hπ : π ∈ D.nd.Z i)
    (hs : Br.sFin D.loc D.nbr i ρ π)
    (hsha : ∀ e ∈ Finset.Ioo 0 D.R.t, Formalism.GaloisCohomology.shaLen (D.nd.ldat (D.nd.l i)) (e : ℤ) < ⊤) :
    D.nd.vcc i π ≤ boundSplit i ρ π dc e' c0 cB := by
  have hROW := admissible_length_of_local i r ρ π dc hdecl e' c0 hrow
  exact length_bound_of_theorem i ρ π dc hdecl e' c0 cB hJ (hN5 hROW hlift hTB) hg0 hg1 hπ hs hsha
end Formalism.MainNotions.EmbeddingTypes
