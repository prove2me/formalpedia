-- Prove2me | solution 1 for GlobalTheory.AdmAll.admissibleConjugatePairPlaces_eq_of_twist_condition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T22:26:12.385892+00:00
-- url     : https://prove2.me/submissions/c815d94a-acc2-4a62-9345-974ab803acff

import Mathlib
import Definitions.hex_30.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMemThPsiOfMemSpan
import Definitions.hex_e5.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SurjConj
import Definitions.hex_fd.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleConjugatePairPlacesEqOfTwistConditionA
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_5f.hex_a9.Thm_GlobalTheory_GalChar_delOf_laws
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_1f.hex_71.Thm_GlobalTheory_SeriesTie_Faithful_injective
import Theorems.hex_6f.hex_d0.Thm_GlobalTheory_SeriesTie_conj_mem_admissibleConjugatePairPlaces
import Theorems.hex_e2.hex_ea.Thm_GlobalTheory_SeriesTie_delU_off
import Theorems.hex_30.hex_42.Thm_GlobalTheory_SeriesTie_delU_on
import Theorems.hex_be.hex_39.Thm_GlobalTheory_SeriesTie_twSet_of_twOK
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_a3.hex_17.Thm_ReciprocityTheory_Gal_exists_isPlaceOver


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie
open Formalism.IndefR.Links
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdmAll
namespace GlobalTheory.AdmAll
theorem _root_.solution : ∀ {D : D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X),
  GlobalTheory.UnivChar.IsUnivChar Y → ∀ (i : X.Tw) (k : ℕ) (Q : Finset (Pl D.host.E)) (M : ℕ)
    (χ : Multiplicative (DelQM D.host (X.l i) Q M) →* (X.Ok i k)ˣ),
    TwOK i k Q (χ.comp (Y.delU i Q M)) → admissibleConjugatePairPlaces X i Q M = Q := by
  intro D N X Y hY i k Q M χ hT
  classical
  refine Finset.Subset.antisymm (admissibleConjugatePairPlaces_subset i Q M) fun v hv => ?_
  by_contra hna
  obtain ⟨A, hA⟩ := exists_isPlaceOver N.Om v
  obtain ⟨σ, hσ, hne⟩ := (hT.2.2.2.2.2.1 v A hA).2 hv
  apply hne
  have h1 : Y.delU i Q M σ = 1 := by
    apply Multiplicative.toAdd.injective
    funext w
    by_cases hw : w.1 ∈ admissibleConjugatePairPlaces X i Q M
    · rw [delU_on hY σ w hw]
      have hvp : v ∉ GalChar.pair D.host w.1 := by
        rintro (h | hc)
        · exact hna (h ▸ hw)
        · exact hna (conj_mem_admissibleConjugatePairPlaces hw hc)
      rw [(GalChar.delOf_laws D.host X.cc (X.l i) M _).2.2.2 v hvp A hA σ hσ]
      rfl
    · rw [delU_off hY (twSet_of_twOK hT) σ w hw]
      rfl
  rw [MonoidHom.comp_apply, h1, map_one]
end GlobalTheory.AdmAll
