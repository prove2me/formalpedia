-- Prove2me | solution 1 for GlobalTheory.RowRealInt.exists_haar_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:51:26.017485+00:00
-- url     : https://prove2.me/submissions/6dc9bdd0-5b69-4143-afa5-094d97c36955

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_04.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatIntegrableAaVacOfConductor
import Definitions.hex_cb.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemValuationEq
import Definitions.hex_27.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastRowRealIteratedIntegralEqConstMulFinite
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowRealInt
namespace GlobalTheory.RowRealInt
theorem _root_.solution {ι : Type} {H : ι → Type} [∀ i, Group (H i)]
    [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)] [∀ i, LocallyCompactSpace (H i)] [∀ i, MeasurableSpace (H i)]
    [∀ i, BorelSpace (H i)] (B R : ∀ i, Subgroup (H i)) (l : List ι)
    (hS : ∀ i ∈ l, IsClosed (B i : Set (H i)) ∧ IsClosed (R i : Set (H i))) :
    ∃ (ρ' : ∀ i, Measure ((R i).subgroupOf (B i))) (μ' : ∀ i, Measure (B i)),
      ∀ i ∈ l, (ρ' i).IsHaarMeasure ∧ (μ' i).IsHaarMeasure := by
  classical
  have e1 : ∀ i, ∃ m : Measure ((R i).subgroupOf (B i)), i ∈ l → m.IsHaarMeasure := by
    intro i
    by_cases hi : i ∈ l
    · haveI : LocallyCompactSpace (B i) := (hS i hi).1.locallyCompactSpace
      have hc : IsClosed (((R i).subgroupOf (B i) : Subgroup (B i)) : Set (B i)) := by
        rw [Subgroup.coe_subgroupOf]
        exact (hS i hi).2.preimage continuous_subtype_val
      haveI : LocallyCompactSpace ((R i).subgroupOf (B i)) := hc.locallyCompactSpace
      exact ⟨Measure.haar, fun _ => inferInstance⟩
    · exact ⟨0, fun h => absurd h hi⟩
  have e2 : ∀ i, ∃ m : Measure (B i), i ∈ l → m.IsHaarMeasure := by
    intro i
    by_cases hi : i ∈ l
    · haveI : LocallyCompactSpace (B i) := (hS i hi).1.locallyCompactSpace
      exact ⟨Measure.haar, fun _ => inferInstance⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose ρ' hρ' using e1
  choose μ' hμ' using e2
  exact ⟨ρ', μ', fun i hi => ⟨hρ' i hi, hμ' i hi⟩⟩
end GlobalTheory.RowRealInt
