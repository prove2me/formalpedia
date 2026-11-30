-- Prove2me | solution 1 for PositivityTheory.Xgn.SmallPotentialLimit.preimage_null
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:45:32.061737+00:00
-- url     : https://prove2.me/submissions/9a2bb8db-b386-4777-9394-c438abb89df9

import Mathlib
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_53.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticSystemRegularityProperties
import Definitions.hex_03.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereIntegralCongrPotentials
import Definitions.hex_fe.hex_4b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInt
import Definitions.hex_57.hex_38.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LogInt
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_c2.hex_7c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_PointsIntegralSmallLimit
import Theorems.hex_2e.hex_e9.Thm_PositivityTheory_Xgn_SmallPotentialLimit_holoOn_comp
import Theorems.hex_c8.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_degree
import Theorems.hex_70.hex_42.Thm_ReciprocityTheory_AnForm_M_analyticNull
import Theorems.hex_db.hex_19.Thm_ReciprocityTheory_AnForm_M_exists_localHomeomorph_of_isDegreeOff
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_e7.hex_1c.Thm_ReciprocityTheory_AnForm_P_LeviFormBoundaryTopology_bdry_iff
import Theorems.hex_d5.hex_b2.Thm_ReciprocityTheory_AnForm_P_LeviFormBoundaryTopology_interior_bdry_eq_empty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial Filter Topology ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.PB
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.SmallPotentialLimit
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {D : ℕ} {σ : Type} {S : AnSys D σ}
  {P : Ideal (MRing ι)} (Re : Realis S P)
namespace PositivityTheory.Xgn.SmallPotentialLimit
theorem _root_.solution : IsNull Re.R.A (Re.π ⁻¹' S.open')ᶜ := by
  have hAn : Re.R.A.IsAnalyticSubset (Re.π ⁻¹' bdry S.s) := by
    intro x
    refine ⟨Re.π ⁻¹' S.L.U (Re.π x), (S.L.isOpen_U _).preimage Re.holo.1, S.L.mem_U _, 1,
      fun _ y => S.s (Re.π x) (Re.π y), fun _ => holoOn_comp Re.holo (S.sec.1 (Re.π x)), ?_⟩
    ext z
    constructor
    · rintro ⟨hz, hzU⟩
      exact ⟨hzU, fun _ => (LeviFormBoundaryTopology.bdry_iff S.sec hzU).1 hz⟩
    · rintro ⟨hzU, hz⟩
      exact ⟨(LeviFormBoundaryTopology.bdry_iff S.sec hzU).2 (hz 0), hzU⟩
  have hInt := LeviFormBoundaryTopology.interior_bdry_eq_empty S.sec S.snc
  have hInt' : interior (Re.π ⁻¹' bdry S.s) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have hns : ¬ interior (Re.π ⁻¹' bdry S.s) ⊆ Re.π ⁻¹' Re.br := fun hs => by
      have := interior_maximal hs isOpen_interior hx
      rw [Re.degree.2.2.2.1] at this
      exact this
    obtain ⟨y, hy, hyb⟩ := Set.not_subset.1 hns
    obtain ⟨E, hyE, hE, -⟩ := exists_localHomeomorph_of_isDegreeOff Re.holo Re.degree y hyb
    have hn : E '' (E.source ∩ interior (Re.π ⁻¹' bdry S.s)) ∈ 𝓝 (E y) :=
      E.image_mem_nhds hyE (inter_mem (E.open_source.mem_nhds hyE) (isOpen_interior.mem_nhds hy))
    have hsub : E '' (E.source ∩ interior (Re.π ⁻¹' bdry S.s)) ⊆ bdry S.s := by
      rintro _ ⟨z, hz, rfl⟩
      rw [← hE hz.1]
      exact (interior_subset hz.2 : z ∈ Re.π ⁻¹' bdry S.s)
    have := mem_interior_iff_mem_nhds.2 (mem_of_superset hn hsub)
    rw [hInt] at this
    exact this
  intro j
  have h := analyticNull Re.R.A _ hAn hInt' j
  have hc : (Re.π ⁻¹' S.open')ᶜ = Re.π ⁻¹' bdry S.s := by
    ext z
    simp [AnSys.open']
  rw [hc]
  rw [Set.inter_comm, (Re.R.A.chart j).image_source_inter_eq'] at h
  exact h
end PositivityTheory.Xgn.SmallPotentialLimit
