-- Prove2me | solution 1 for GlobalTheory.CuspSpectrum.L2cusp_le_L2disc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:32:37.726646+00:00
-- url     : https://prove2.me/submissions/facd1fa5-6644-4d9e-bf51-2947664fef9d

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_31.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsCompactOperatorOfIsHilbertSchmidt
import Definitions.hex_cc.hex_a9.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsClosedEmbeddingOfLocallyCompact
import Definitions.hex_8a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMapInfFinEquivEqProd
import Definitions.hex_58.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCompOfIsTraceClass
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CuspDiscreteDecompositionOfTraceClass
import Theorems.hex_15.hex_db.Thm_Formalism_L2_DIV_map_injective_of_injective
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5f.hex_f9.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_isSubrep_rep_iff
import Theorems.hex_98.hex_05.Thm_GlobalTheory_AutomorphicL2Unitary_IsTopIrreducible_disc_eq_top
import Theorems.hex_d6.hex_2b.Thm_GlobalTheory_AutomorphicL2Unitary_disc_le
import Theorems.hex_5a.hex_d9.Thm_GlobalTheory_DiscreteSum_IsDiscreteSum_disc_eq_top
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta MeasureTheory Set Filter NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.Cusp GlobalTheory.AutMult GlobalTheory.DiscreteSum GlobalTheory.Orb GlobalTheory.AdelicU GlobalTheory.SplitWeil
open scoped Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory
open GlobalTheory.CuspSpectrum
variable {D : D7} {V : HSp D} {μ : Measure (GA D V)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
namespace GlobalTheory.CuspSpectrum
theorem _root_.solution (h : IsDiscreteSum (Rcusp V μ)) : L2cusp V μ ≤ L2discG V μ := fun F hF => by
  have hW := isSubrep_L2cusp V μ
  refine (h.disc_eq_top.ge.trans (disc_le (U := (L2discG V μ).comap (L2cusp V μ).subtype)
    ((isSubrep_disc (π := RG V μ)).1.preimage continuous_subtype_val) fun X hX => ?_) : ⊤ ≤ _)
    (Submodule.mem_top (x := ⟨F, hF⟩))
  refine Submodule.map_le_iff_le_comap.1 (IsIrredSubrep.le_disc ⟨hW.isSubrep_rep_iff.1 hX.1,
    fun e => hX.2.1 (Submodule.map_injective_of_injective (Submodule.injective_subtype _) (e.trans (Submodule.map_bot _).symm)), fun U hU hs => ?_⟩)
  have e : (U.comap (L2cusp V μ).subtype).map (L2cusp V μ).subtype = U :=
    Submodule.map_comap_eq_self (hU.trans (LinearMap.map_le_range))
  rcases hX.2.2 (U.comap (L2cusp V μ).subtype) ((Submodule.comap_mono hU).trans
    (Submodule.comap_map_eq_of_injective (Submodule.injective_subtype _) X).le)
    (hW.isSubrep_rep_iff.2 (e.symm ▸ hs)) with h0 | h0
  · exact .inl (by rw [← e, h0, Submodule.map_bot])
  · exact .inr (by rw [← e, h0])
end GlobalTheory.CuspSpectrum
