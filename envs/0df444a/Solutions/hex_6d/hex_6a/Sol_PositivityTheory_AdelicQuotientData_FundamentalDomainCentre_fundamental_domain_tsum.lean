-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.FundamentalDomainCentre.fundamental_domain_tsum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T05:42:20.139427+00:00
-- url     : https://prove2.me/submissions/fdb7eea9-ace3-4dcb-84b3-029333250726

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Definitions.hex_01.hex_36.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_FundamentalDomainCentre
import Theorems.hex_40.hex_c6.Thm_PositivityTheory_AdelicQuotientData_FundamentalDomainCentre_rational_centre_injective
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
attribute [local instance] GlobalTheory.CuspRep.CuspidalL2GL.discreteTopology_latticeGL
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.FundamentalDomainCentre
set_option synthInstance.maxHeartbeats 400000
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
namespace PositivityTheory.AdelicQuotientData.FundamentalDomainCentre
theorem _root_.solution (hD : D0) (hk : 1 ≤ k) (g : GA E k) :
    ∑' p : GL (Fin k) E × ℤ, (fdL E k).indicator (1 : GA E k → ℝ≥0∞)
      (ratGL E k p.1 * splitCentre E k 1 ^ p.2 * g) = 1 := by
  obtain ⟨⟨x, hx⟩, hxg, huniq⟩ := GlobalTheory.AutomorphicL2Unitary.existsUnique_stdDom (latticeGL E k) g
  obtain ⟨γ, n, rfl⟩ := GlobalTheory.CuspRep.CuspidalL2GL.mem_latticeGL_iff.1 hx
  have hmem : ratGL E k γ * splitCentre E k 1 ^ n * g ∈ fdL E k := hxg
  rw [tsum_eq_single (γ, n)]
  · exact Set.indicator_of_mem hmem _
  · rintro ⟨γ', n'⟩ hne
    have hnm : ratGL E k γ' * splitCentre E k 1 ^ n' * g ∉ fdL E k := by
      intro hm'
      have hm : ratGL E k γ' * splitCentre E k 1 ^ n' ∈ latticeGL E k :=
        GlobalTheory.CuspRep.CuspidalL2GL.mem_latticeGL_iff.2 ⟨γ', n', rfl⟩
      obtain ⟨e1, e2⟩ := rational_centre_injective hD hk (congrArg Subtype.val (huniq ⟨_, hm⟩ hm'))
      exact hne (by rw [e1, e2])
    first
    | exact Set.indicator_of_notMem hnm _
    | exact Set.indicator_of_not_mem hnm _
end PositivityTheory.AdelicQuotientData.FundamentalDomainCentre
