-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Norm.theorem_n5_of_normalized_items
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:22:17.78873+00:00
-- url     : https://prove2.me/submissions/0fc9af1f-4fdd-48e4-b9cb-87488a9e8c16

import Definitions.hex_58.hex_41.Def_Formalism_AdmissibleDesigns_GlobalIndexTheoremPlacesOfRNAdm
import Definitions.hex_f7.hex_14.Def_Formalism_AdmissibleDesigns_TheoremN5OfNormalizedItems
import Theorems.hex_be.hex_a1.Thm_Formalism_MainNotions_N_K_Norm_rhoCont_of
import Theorems.hex_fa.hex_2a.Thm_Formalism_MainNotions_N_K_Norm_globalIndexTheoremPlaces_of_rN


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions.N Topology
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Norm
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
namespace Formalism.MainNotions.N.K.Norm
theorem _root_.solution (dc : TruncatedSeriesCountingIdentities.Decl D i) (lenRow : HeightOneSpectrum (𝓞 D.host.E) → ℚ)
    (e' : HeightOneSpectrum (𝓞 D.host.E) → ℕ) (cB : ℕ)
    (H : AdmR i (rN i r ρ π) ρ π → LargeLevelLemmas.GlobalIndexTheoremPlaces i (rN i r ρ π) ρ π dc lenRow e' cB)
    (hA : AdmR i r ρ π) : LargeLevelLemmas.GlobalIndexTheoremPlaces i r ρ π dc lenRow e' cB :=
  globalIndexTheoremPlaces_of_rN i r ρ π dc lenRow e' cB (rhoCont_of i r ρ π hA.2.2.2.2.2.2.2.2.2.2.2.1 hA.2.2.2.2.2.2.2.2.2.1) H hA
end Formalism.MainNotions.N.K.Norm
