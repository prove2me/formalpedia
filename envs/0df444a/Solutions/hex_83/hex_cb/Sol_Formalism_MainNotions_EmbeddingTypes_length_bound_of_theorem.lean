-- Prove2me | solution 1 for Formalism.MainNotions.EmbeddingTypes.length_bound_of_theorem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:02:34.909136+00:00
-- url     : https://prove2.me/submissions/a0b90c3c-f489-4384-a90f-6648dfc5219b

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted
import Theorems.hex_24.hex_21.Thm_Formalism_MainNotions_EmbeddingTypes_sum_lenW_split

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
    (hJ : ∀ u (hu : u ∈ dc.col), Br.jW D.loc D.nbr i u ((dc.cover u).1 (Or.inr hu)) ρ π ≤
      locDeg D.host.E u * D.R.m)
    (hthm : Formalism.MainNotions.TruncatedSeriesCountingIdentities.GlobalLatticeIndexTheorem i ρ π dc (lenRowSplit i dc e' c0) (fun _ => e') cB)
    (hg0 : D.nd.l i ≠ D.host.g 0) (hg1 : D.nd.l i ≠ D.host.g 1) (hπ : π ∈ D.nd.Z i)
    (hs : Br.sFin D.loc D.nbr i ρ π)
    (hsha : ∀ e ∈ Finset.Ioo 0 D.R.t, Formalism.GaloisCohomology.shaLen (D.nd.ldat (D.nd.l i)) (e : ℤ) < ⊤) :
    D.nd.vcc i π ≤ boundSplit i ρ π dc e' c0 cB := by
  have h1 := hthm hg0 hg1 hπ hs hsha
  have h2 := sum_lenW_split i ρ π dc hdecl e' c0 hJ
  unfold boundSplit
  linarith
end Formalism.MainNotions.EmbeddingTypes
