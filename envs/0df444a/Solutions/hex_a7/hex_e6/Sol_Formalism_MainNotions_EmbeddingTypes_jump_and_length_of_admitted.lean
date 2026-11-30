-- Prove2me | solution 1 for Formalism.MainNotions.EmbeddingTypes.jump_and_length_of_admitted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:03:48.893427+00:00
-- url     : https://prove2.me/submissions/c09b3004-537a-42c1-bdb4-4674e7a602bd

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted
import Theorems.hex_89.hex_d4.Thm_Formalism_MainNotions_EmbeddingTypes_jump_bound_of_admitted
import Theorems.hex_01.hex_65.Thm_Formalism_MainNotions_EmbeddingTypes_length_bound_of_admitted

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
open Formalism.MainNotions.TruncatedSeriesCountingIdentities (Decl CoefExt locC)
variable {D : D7}
variable (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i) (dc : Decl D i)
variable {ep : Bool}
namespace Formalism.MainNotions.EmbeddingTypes
theorem _root_.solution (e' : ℕ) (c0 : HeightOneSpectrum (𝓞 D.host.E) → ℕ) (cB : ℕ)
    (hA : admitted i r ρ π dc ep e' c0 cB) (hL : hypL i) (hD : hypDecl i dc ep) (hπ : π ∈ D.nd.Z i) :
    JumpConditions i ρ π dc ∧ ColengthRowPlaceBound i r ρ π dc e' c0 := by
  obtain ⟨-, hG2, -, -, -, -, -, h56, -, -, -, hBK, -, hLiftRow, hH0, -, -, -, -, -, -, hTie, -, -, -,
    -, -, hBl, hDual, hT2, hW, hFil, hH1f, -, hCont, hTD⟩ := hA
  exact ⟨jump_bound_of_admitted i r ρ π dc hL hD hπ hG2 hBl h56 hBK hTie hW hFil hCont,
    length_bound_of_admitted i r ρ π dc e' c0 hL hD hπ hG2 hBl hBK hTie hLiftRow hH0 hDual hT2 hFil hH1f hCont hTD⟩
end Formalism.MainNotions.EmbeddingTypes
