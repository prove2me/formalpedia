-- Prove2me | solution 1 for GlobalTheory.splitCase_bound_at_point_of_admitted_items
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:58:07.321415+00:00
-- url     : https://prove2.me/submissions/d5832251-cf28-458d-a483-8cd8f3c90f66

import Mathlib
import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted
import Definitions.hex_d8.hex_1c.Def_Formalism_AdmissibleDesigns_AdmG5OfAdm51AdmG5
import Definitions.hex_ad.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerLengthBoundAtPointStatement
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitCaseBoundAtPointOfAdmittedItems
import Theorems.hex_46.hex_28.Thm_Formalism_MainNotions_EmbeddingTypes_admissible_length_of_local
import Theorems.hex_a7.hex_e6.Thm_Formalism_MainNotions_EmbeddingTypes_jump_and_length_of_admitted
import Theorems.hex_83.hex_cb.Thm_Formalism_MainNotions_EmbeddingTypes_length_bound_of_theorem
import Theorems.hex_8e.hex_42.Thm_Formalism_MainNotions_N_K_SplitLatticeDiagonal_admG5_of_adm51_admG5
import Theorems.hex_10.hex_a7.Thm_GlobalTheory_T_globalLatticeIndexTheorem_of_lengthBoundAtPlaces


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : GlobalTheory.Published.GlobalArtinReciprocity → Formalism.GaloisCohomology.LocalTateDualityK →
    Formalism.GaloisCohomology.LocalEulerCharK → ∀ (D : D7) (i : D.nd.Loc)
    (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
    (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i) (dc : TruncatedSeriesCountingIdentities.Decl D i)
    (ep : Bool) (e' : ℕ) (c0 : HeightOneSpectrum (𝓞 D.host.E) → ℕ) (cB : ℕ),
    EmbeddingTypes.admitted i r ρ π dc ep e' c0 cB →
    (D.nd.l i ≠ D.host.g 0 → D.nd.l i ≠ D.host.g 1 → π ∈ D.nd.Z i → TruncatedSeriesCountingIdentities.admG2 i r ρ π) →
    EmbeddingTypes.aux₃ i r ρ π dc ep e' c0 cB := by
  intro hAR hTD hEC D i r ρ π dc ep e' c0 cB hA hG2 hL hD hπ
  obtain ⟨hJ, hRow⟩ := EmbeddingTypes.jump_and_length_of_admitted i r ρ π dc e' c0 cB hA hL hD hπ
  obtain ⟨g1, -, g3, g4, g578, g5x, g6, -, a51, -, -, hBK, hLc, -, -, hTB, unr, ct, -, dcm, -, tie, -,
    font, -, fin, -⟩ := hA
  have g5 : TruncatedSeriesCountingIdentities.admG5 i r := Formalism.MainNotions.N.K.SplitLatticeDiagonal.admG5_of_adm51_admG5 i r ρ π hπ a51 g578
  have g2 : TruncatedSeriesCountingIdentities.admG2 i r ρ π := hG2 hL.2.2.2.1 hL.2.2.2.2 hπ
  refine ⟨hJ, hRow, fun hs hsha _ => ?_⟩
  have hthm := GlobalTheory.T.globalLatticeIndexTheorem_of_lengthBoundAtPlaces hAR hTD hEC D i r ρ π dc (EmbeddingTypes.lenRowSplit i dc e' c0) (fun _ => e') cB
    g1 g2 g3 g4 g5 g5x g6 hBK.1 hBK.2 ct dcm font fin tie a51 unr
    (EmbeddingTypes.admissible_length_of_local i r ρ π dc hD.2 e' c0 hRow) hLc hTB
  exact EmbeddingTypes.length_bound_of_theorem i ρ π dc hD.2 e' c0 cB hJ hthm hL.2.2.2.1 hL.2.2.2.2 hπ hs hsha
end GlobalTheory
