-- Prove2me | solution 1 for GlobalTheory.SepRows.RowRapidPf.rowRapid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T21:41:47.806667+00:00
-- url     : https://prove2.me/submissions/0a54a533-a650-440d-8403-572a1cf7bd15

import Mathlib
import Definitions.hex_d8.hex_55.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ParRowZero
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_a6.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MultTApplyRapidDec
import Definitions.hex_24.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelTowerRapidDecay
import Theorems.hex_30.hex_f9.Thm_GlobalTheory_SepRows_RowRapidPf_multT_le_empty
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_82.hex_db.Thm_GlobalTheory_ChainOnto_MultRapid_multT_apply_rapidDec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.SepRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SepRows GlobalTheory.SepRows.RowRapidPf
namespace GlobalTheory.SepRows.RowRapidPf
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → RowTower → RowRapid := by
  intro hP hT D hq hs T L μ0 hL sc hc G W M hM M₀ hM₀ t ht w
  have ht' : t ∈ MultT W.θ M₀ ∅ 1 := multT_le_empty W.θ M₀ _ _ ht
  have key : ∀ ρ Φ n (h : n ≤ D.R.m),
      PathConv W M (rowPath T 0 n) (rowFam 0 n fun i => W.datum ρ Φ (Fin.castLE h i)) (t w) ∧
        RapidDec (G.V (.grid n 0)) (part W M ρ Φ (t w) n h) := by
    intro ρ Φ n h
    obtain ⟨S, MB, -, -, vec, hv⟩ := hT D hq hs T L μ0 hL sc hc G W M hM M₀ hM₀ n h
    obtain ⟨F', hF', hF⟩ := hv t ht' Φ
    obtain ⟨hcv, heq⟩ := hF ρ w
    refine ⟨hcv, ?_⟩
    rw [heq]
    exact (GlobalTheory.ChainOnto.MultRapid.multT_apply_rapidDec hP.cuspRapidDecay D _ S MB W.θ W.θ_is ∅ 1 F' hF' (vec ρ w)).2.2
  exact ⟨fun ρ Φ n h => (key ρ Φ n h).2, fun ρ Φ => (key ρ Φ D.R.m le_rfl).1⟩
end GlobalTheory.SepRows.RowRapidPf
