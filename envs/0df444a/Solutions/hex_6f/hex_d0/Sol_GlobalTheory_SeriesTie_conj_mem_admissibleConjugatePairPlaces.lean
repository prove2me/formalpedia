-- Prove2me | solution 1 for GlobalTheory.SeriesTie.conj_mem_admissibleConjugatePairPlaces
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:55:45.850308+00:00
-- url     : https://prove2.me/submissions/34ce6ebe-51f8-4e96-808b-08f56eda1d74

import Mathlib
import Definitions.hex_96.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPlaceModelPlaceMap
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_9a.hex_5f.Def_Formalism_SharpRestriction_LevelLetterCocycles_TWSet
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_a4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniversalAnticyclotomicCharacterLaws
import Definitions.hex_7c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCmAdeleUnitCharacterReadingHeckeChar
import Definitions.hex_29.hex_12.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsSplitOfMemAdmissibleConjugatePairPlaces
import Theorems.hex_21.hex_c8.Thm_Formalism_EigenvalueLevelCeiling_pair_comm
import Theorems.hex_d6.hex_f0.Thm_Formalism_LogVandermondeBounds_product_first_zeroth_parts_pair_comm
import Theorems.hex_58.hex_4d.Thm_GlobalTheory_GalChar_isConjPl_symm
import Theorems.hex_a6.hex_d3.Thm_GlobalTheory_GalChar_isConjPl_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries
open Formalism.IndefR.Links (PolF Vc Wc)
open Neutral.B1 (Ideles)
open GlobalTheory.HeckeGal (Gab toAb IsGlobalArtin)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.SeriesTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
namespace GlobalTheory.SeriesTie
theorem _root_.solution {i : X.Tw} {Q : Finset (Pl D.host.E)} {M : ℕ} {P P' : Pl D.host.E} (h : P ∈ admissibleConjugatePairPlaces X i Q M)
    (hc : IsConjPl D.host P P') : P' ∈ admissibleConjugatePairPlaces X i Q M := by
  classical
  obtain ⟨h1, P'', h2, h3, h4⟩ := mem_admissibleConjugatePairPlaces_iff.1 h
  obtain rfl := GlobalTheory.GalChar.isConjPl_unique hc h3
  exact mem_admissibleConjugatePairPlaces_iff.2 ⟨h2, P, h1, GlobalTheory.GalChar.isConjPl_symm hc, by rwa [Finset.pair_comm]⟩
end GlobalTheory.SeriesTie
