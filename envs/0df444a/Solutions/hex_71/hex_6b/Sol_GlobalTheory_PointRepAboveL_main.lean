-- Prove2me | solution 1 for GlobalTheory.PointRepAboveL.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:17:54.518346+00:00
-- url     : https://prove2.me/submissions/569364a2-9a3a-4d15-9912-67838979fdae

import Mathlib
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_23.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisRepBaseChange
import Definitions.hex_97.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepUniqueBaseChange
import Definitions.hex_a3.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmG2PairOfAdmissible
import Theorems.hex_a2.hex_83.Thm_GlobalTheory_PointRepAboveL_compat_above
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_98.hex_5f.Thm_Formalism_MainNotions_SumRepresentations_contQ_of_continuous
import Theorems.hex_9a.hex_eb.Thm_Formalism_MainNotions_SumRepresentations_not_over_of_ne
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key
import Theorems.hex_4e.hex_cd.Thm_GlobalTheory_WeilDeligne_WD_unr_tw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.PointRepAboveL
namespace GlobalTheory.PointRepAboveL
theorem _root_.solution : ∀ D : D7, SumRepresentations.tie0 D → SumRepresentations.adm1 D → SumRepresentations.adm2 D → SumRepresentations.adm5 D → AdmissibleParameterJ.DeRhamFamilyAway D ∧ AdmissibleParameterJ.DeRhamFamilyTypePrimes D := by
  intro D h0 h1 h2 h5
  have key : ∀ i x, ∃ P Pa, D.naut.ptV i P = some x ∧ IsBCV D.nd D.naut i P Pa := fun i x => by
    obtain ⟨P, hP⟩ := D.naut.pt_surj i x
    obtain ⟨Pa, hPa⟩ := h1 i P
    exact ⟨P, Pa, hP, hPa⟩
  refine ⟨fun i r hr w hw => ?_, fun i r hr _ w hw x => ?_⟩
  · have hl : (D.nd.l i).Prime := Fact.out
    refine ⟨fun hl0 hl1 x => ?_, fun _ x hm => ?_⟩
    · obtain ⟨P, Pa, hP, hB⟩ := key i x
      have h := compat_above D h0 h2 h5 i r hr x P Pa hP hB w hw
      have hc : SumRepresentations.At.ContQ D.nd i (mapRep (iotaOQ D.nd D.naut i) (r x)) :=
        SumRepresentations.contQ_of_continuous D.nd D.naut i (r x) (hr x).1
      refine ⟨(D.naut.wdOf_unrL i _ w hw hc h.1).1 ?_, h.2.2⟩
      rw [h.2.1, D.naut.unr_tw]
      by_cases hs : IsSplitPl D.host w
      · rw [hB.2.2.2.1 w hs]
        refine D.naut.locV_unr i P w hs (fun hq => D.nd.SQ_l i w (Or.inr hq) hw) (fun k => ?_) ?_
        · have hk : D.nd.l i ≠ D.host.g k := by
            fin_cases k
            · exact hl0
            · exact hl1
          exact SumRepresentations.not_over_of_ne hl (D.host.g_prime k) hk hw
        · split_ifs with hpd
          · exact SumRepresentations.not_over_of_ne hl D.host.pde'_prime (hpd ▸ D.host.pde_ne) hw
          · exact SumRepresentations.not_over_of_ne hl D.host.pde_prime hpd hw
      · exact (hB.2.2.2.2.1 w hs).1
    · obtain ⟨P, Pa, hP, hB⟩ := key i x
      have h := compat_above D h0 h2 h5 i r hr x P Pa hP hB w hw
      have hc : SumRepresentations.At.ContQ D.nd i (mapRep (iotaOQ D.nd D.naut i) (r x)) :=
        SumRepresentations.contQ_of_continuous D.nd D.naut i (r x) (hr x).1
      refine (D.naut.wdOf_mono0L i _ w hw hc h.1).1 ?_
      rw [h.2.1, D.naut.monomial_twist_iff]
      exact hm P Pa hP hB
  · obtain ⟨P, Pa, hP, hB⟩ := key i x
    have h := compat_above D h0 h2 h5 i r hr x P Pa hP hB w hw
    exact ⟨h.1, h.2.2⟩
end GlobalTheory.PointRepAboveL
