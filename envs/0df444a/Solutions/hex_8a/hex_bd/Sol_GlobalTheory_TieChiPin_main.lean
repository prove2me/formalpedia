-- Prove2me | solution 1 for GlobalTheory.TieChiPin.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:00:15.676595+00:00
-- url     : https://prove2.me/submissions/562f1f30-7753-409f-ab53-30cf8118493c

import Mathlib
import Definitions.hex_0d.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTypeGroupBlockLift
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_9a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroInertia_36e5d1c092e6294f
import Definitions.hex_fc.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTrueReadingWithLawsStatement
import Definitions.hex_fc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameCharacterLabelStatement
import Definitions.hex_6b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlaceOfOverTypePrimeStatement
import Definitions.hex_fe.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChiDeRhamWeilDeligneStatement
import Definitions.hex_4b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabRcAtMulUnr
import Definitions.hex_72.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameLabelDeterminantStatement
import Definitions.hex_ce.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsTerBis
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_cc.hex_cc.Thm_GlobalTheory_LabFixed_labFixed
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_98.hex_f8.Thm_GlobalTheory_T_chi_de_rham_weil_deligne
import Theorems.hex_e9.hex_62.Thm_GlobalTheory_T_exists_true_reading_with_laws
import Theorems.hex_ed.hex_47.Thm_GlobalTheory_T_isSplitPlace_of_over_type_prime
import Theorems.hex_98.hex_b4.Thm_GlobalTheory_T_tame_character_label
import Theorems.hex_da.hex_f1.Thm_GlobalTheory_T_tame_label_determinant
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin GlobalTheory.PendOf
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.TieChiPin
namespace GlobalTheory.TieChiPin
theorem _root_.solution : GlobalTheory.NRows.Hypotheses₂ → GlobalTheory.Published.DepthZeroInertia → ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (D : D7) (P : Pin hL D), (∀ i : D.nd.Loc, Nonempty (RowMod D P.rep (D.nd.j i))) → LabAll D P.T → ChiTOk D P.cf → PairedCharacterCondition.tieChi (D := D) := by
  intro hPr hDZ hL D P hRow hLab hChi i k hl v
  obtain ⟨S, hS, -, -⟩ := GlobalTheory.T.exists_true_reading_with_laws hPr.fin hL D P hRow
  have hsp : IsSplitPl D.host (D.naut.plGw k v) := GlobalTheory.T.isSplitPlace_of_over_type_prime D k _ (D.naut.plGw_over k v)
  obtain ⟨htame, hχ, u, hu, hlab⟩ := GlobalTheory.T.tame_character_label hPr hDZ hL D P hChi S hS i k v hsp
  refine ⟨u, hu, fun w hw => ⟨fun hw0 => ?_, fun hc => ?_⟩⟩
  · obtain ⟨hdR, hwd⟩ := GlobalTheory.T.chi_de_rham_weil_deligne hPr hL D P i w hw
    refine ⟨hdR, ?_⟩
    rw [hwd, hw0]
    rw [GlobalTheory.LabFixed.labFixed hPr hL D P S hS i k v hsp hχ, hlab]
  · obtain ⟨hdR, hwd⟩ := GlobalTheory.T.chi_de_rham_weil_deligne hPr hL D P i w hw
    refine ⟨hdR, ?_⟩
    rw [hwd]
    exact GlobalTheory.T.tame_label_determinant hPr hL D P hLab S hS i k v hsp hχ u htame hlab w hc _
end GlobalTheory.TieChiPin
