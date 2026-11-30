-- Prove2me | solution 1 for GlobalTheory.HubLoc.localField_unramified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:25:39.248633+00:00
-- url     : https://prove2.me/submissions/676ba41e-ab8f-4a7d-b6d0-a5ca7c50121d

import Mathlib
import Definitions.hex_f2.hex_c2.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SplitPlaceTypes
import Definitions.hex_ab.hex_cf.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_SplitRowIffOfIsEmpty
import Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Definitions.hex_5e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SqrtNegPrimeMemKur
import Definitions.hex_9e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalFieldUnramified
import Theorems.hex_37.hex_c0.Thm_Formalism_BasicNotions_Loc_GoodCoef_good_one
import Theorems.hex_c9.hex_98.Thm_Formalism_HC_HostRaw_dvd_condN_iff_small
import Theorems.hex_a1.hex_5f.Thm_Formalism_HC_HostRaw_two_mem_small
import Theorems.hex_d9.hex_88.Thm_GlobalTheory_HubLoc_good_one
import Theorems.hex_3b.hex_8e.Thm_GlobalTheory_HubLoc_kw_le_Kur_of_ne
import Theorems.hex_3c.hex_9f.Thm_GlobalTheory_HubLoc_le_Ks_one_of_Kur


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.FrobeniusOrbits GlobalTheory.IndefiniteRowSideFullHecke.SplitPlaceTypes
open GlobalTheory GlobalTheory.HubLoc
namespace GlobalTheory.HubLoc
theorem _root_.solution : ∀ (D : D7) (i : D.nd.Loc), D.nd.l i ∉ D.host.small → D.nd.l i ≠ D.host.q → D.nd.l i ≠ D.host.d → ∀ (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i)), Loc.K0 (D.nbr i w hw).Kw = (D.nbr i w hw).Kw.1 ∧ (D.nbr i w hw).Kw.1 ≤ Loc.Ks (D.nbr i w hw).Kw 1 ∧ Loc.Good (D.nbr i w hw).Kw 1 (D.nbr i w hw).LL := by
  intro D i hs hq hd w hw
  have h2 : D.nd.l i ≠ 2 := fun e => hs (e ▸ D.host.toHostRaw.two_mem_small)
  have hN : ¬ D.nd.l i ∣ D.host.condN := fun h => by
    rcases (D.host.toHostRaw.dvd_condN_iff_small (Fact.out : (D.nd.l i).Prime)).1 h with h | h | h
    exacts [hs h, hq h, hd h]
  have hK := kw_le_Kur_of_ne i hN w hw
  have h1 := le_Ks_one_of_Kur _ hK
  exact ⟨inf_eq_left.2 hK, h1, (D.self_good i w hw).good_one (D.nbr i w hw).LL_split h2 h1⟩
end GlobalTheory.HubLoc
