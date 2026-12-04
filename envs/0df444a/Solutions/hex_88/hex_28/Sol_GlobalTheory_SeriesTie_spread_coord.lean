-- Prove2me | solution 1 for GlobalTheory.SeriesTie.spread_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:36:58.249056+00:00
-- url     : https://prove2.me/submissions/ca6bfe3d-2f6c-4b27-a8b7-42da30cc45ff

import Mathlib
import Definitions.hex_96.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPlaceModelPlaceMap
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_9a.hex_5f.Def_Formalism_SharpRestriction_LevelLetterCocycles_TWSet
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_a4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniversalAnticyclotomicCharacterLaws
import Definitions.hex_7c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCmAdeleUnitCharacterReadingHeckeChar
import Definitions.hex_29.hex_12.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsSplitOfMemAdmissibleConjugatePairPlaces
import Theorems.hex_6f.hex_d0.Thm_GlobalTheory_SeriesTie_conj_mem_admissibleConjugatePairPlaces
import Theorems.hex_08.hex_91.Thm_GlobalTheory_SeriesTie_ne_of_split
import Theorems.hex_b6.hex_48.Thm_GlobalTheory_SeriesTie_isSplit_of_mem_admissibleConjugatePairPlaces
import Theorems.hex_7f.hex_29.Thm_GlobalTheory_SeriesTie_coord_apply
import Theorems.hex_0b.hex_6b.Thm_GlobalTheory_SeriesTie_spread_apply
import Theorems.hex_53.hex_e4.Thm_GlobalTheory_SeriesTie_spread_of_not_mem
import Theorems.hex_1e.hex_14.Thm_GlobalTheory_SeriesTie_spread_of_mem
import Theorems.hex_58.hex_4d.Thm_GlobalTheory_GalChar_isConjPl_symm
import Theorems.hex_a6.hex_d3.Thm_GlobalTheory_GalChar_isConjPl_unique
import Theorems.hex_ef.hex_f5.Thm_GlobalTheory_PlaceModel_mem_half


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
variable (Y : NExp D.R D.host D.what₂ D.LL0 N X) (i : X.Tw) (Q : Finset (Pl D.host.E)) (M : ℕ)
variable (ch : Set (Pl D.host.E))
variable {ch}
namespace GlobalTheory.SeriesTie
theorem _root_.solution (hch : IsChoice ch) (σ : G D.host.E N.Om) (v : ↥Q) :
    spread Y i Q M ch (fun P => Multiplicative.toAdd (coord Y i (admissibleConjugatePairPlaces X i Q M) M P.1 σ)) v =
      Multiplicative.toAdd (coord Y i (admissibleConjugatePairPlaces X i Q M) M v.1 σ) := by
  by_cases hv : v.1 ∈ admissibleConjugatePairPlaces X i Q M
  · by_cases hc : v.1 ∈ ch
    · exact spread_of_mem Y i Q M hch _ v (mem_half.2 ⟨hv, hc⟩)
    · obtain ⟨-, P, -, hP, -⟩ := mem_admissibleConjugatePairPlaces_iff.1 hv
      have hne : v.1 ≠ P := ne_of_split (isSplit_of_mem_admissibleConjugatePairPlaces hv) hP
      have hPc : P ∈ ch := by
        by_contra h
        exact hc ((hch.pair _ _ hP hne).2 h)
      have hPa := conj_mem_admissibleConjugatePairPlaces hv hP
      have hP' := GlobalTheory.GalChar.isConjPl_symm hP
      rw [spread_apply, Finset.sum_eq_single ⟨P, mem_half.2 ⟨hPa, hPc⟩⟩, weight, if_neg hne, dif_pos ⟨hv, hP'⟩,
        coord_apply _ _ _ _ hv, coord_apply _ _ _ _ hPa]
      · exact ((Y.delU_conj i _ M P hPa v.1 hv hP').choose_spec σ).symm
      · intro P' _ h'
        rw [weight, if_neg fun e : v.1 = P'.1 => hc (e ▸ (mem_half.1 P'.2).2), dif_neg fun h => h' (Subtype.ext
          (GlobalTheory.GalChar.isConjPl_unique (GlobalTheory.GalChar.isConjPl_symm h.2) hP)), zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
  · rw [spread_of_not_mem Y i Q M ch _ v hv, coord, dif_neg hv]
    rfl
end GlobalTheory.SeriesTie
