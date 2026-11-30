-- Prove2me | solution 1 for GlobalTheory.WeightRows.kappa_entries_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:53:35.638128+00:00
-- url     : https://prove2.me/submissions/9bb8b42f-3de3-4f37-abc8-64c13f652331

import Mathlib
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmQuadraticFormEqAlternatingForm
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_c3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_KappaRowsEntriesLeSizes
import Theorems.hex_ec.hex_6a.Thm_Formalism_BasicNotions_DV_aPlusQ_eq
import Theorems.hex_5f.hex_4e.Thm_Formalism_MainNotions_DIV_Cons_even_nV
import Theorems.hex_6b.hex_2a.Thm_Formalism_MainNotions_DIV_Cons_kaWt_big
import Theorems.hex_e3.hex_ac.Thm_Formalism_MainNotions_DIV_Cons_kaWt_small


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.Indef.Tree.DepthCond Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF (AvFSt HTFSt UpFSt)
open GlobalTheory.RunDepth GlobalTheory.CharDepth
open GlobalTheory GlobalTheory.WeightRows
namespace GlobalTheory.WeightRows
theorem _root_.solution : ∀ (D : D7) (L : SizeData₂ D) (Pm : ParameterChoice' D L) (Tp : ParamsT D L Pm) (hK : DV.KapDef D) (j : ℕ), InR D j → ∀ τ : D.what₂.Tau, (∀ i, i.1 < D.R.k - 1 → ((kaR Tp hK j).aP τ i : ℝ) ≤ wj D j τ + L.Sc) ∧ (∀ i, D.R.k - 1 ≤ i.1 → ((kaR Tp hK j).aP τ i : ℝ) ≤ L.etaSz) ∧ ∀ i, ((kaR Tp hK j).aM τ i : ℝ) ≤ L.etaSz := by
  intro D L Pm Tp hK j hj τ
  have h1 := hj.1
  have h2 := hj.2
  have hk : 5 ≤ D.R.k := by have := D.R.m_add_three_le_k; have := D.R.two_le_m; omega
  have a9 : (0 : ℝ) ≤ D.R.t := Nat.cast_nonneg _
  have big : ∀ i : Fin (D.R.sigW j).1, ((kaR Tp hK j).aP τ i : ℝ) ≤
      ((DV.sigPar D τ i : ℚ) : ℝ) + (((D.hc τ).e ⟨j - 1, by omega⟩ : ℚ) : ℝ) := by
    intro i
    have hi : i.1 < D.R.k + j - 1 := i.2
    have hi' : i.1 + 2 ≤ D.R.k + j := by omega
    have hr : (i.1 : ℝ) + 2 ≤ D.R.k + j := by exact_mod_cast hi'
    have e1 := kaWt_big D hK (even_nV Tp) j h1 h2 τ i
    have e2 := (hK j h1 h2 τ).1 i
    rw [← e1, DV.aPlusQ_eq] at e2
    unfold DV.eQ at e2
    rw [dif_pos ⟨h1, h2⟩] at e2
    have e3 := congrArg (fun q : ℚ => (q : ℝ)) e2
    push_cast at e3
    unfold kaR
    linarith
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i => ?_⟩
  · have b := big i
    unfold DV.sigPar at b
    rw [dif_pos hi] at b
    have a1 := (L.cloud_v τ ⟨i.1, hi⟩).2
    unfold wj
    rw [dif_pos (by omega : j - 1 < D.R.m)]
    linarith
  · have b := big i
    have hi2 : i.1 < D.R.k + j - 1 := i.2
    have hb : i.1 - (D.R.k - 1) < D.R.m := by omega
    unfold DV.sigPar at b
    rw [dif_neg (by omega), dif_pos hb] at b
    have a2 := (abs_le.1 (L.be_close τ ⟨i.1 - (D.R.k - 1), hb⟩ ⟨j - 1, by omega⟩)).1
    push_cast at a2 b
    linarith
  · have hs : (D.R.sigW j).2 = D.R.m - j := rfl
    have e1 := kaWt_small D hK (even_nV Tp) j h1 h2 τ i
    have e2 := (hK j h1 h2 τ).2 (Fin.rev i)
    have hi := (Fin.rev i).2
    unfold DV.aMinusQ DV.eQ at e2
    rw [dif_pos (by omega), dif_pos ⟨h1, h2⟩] at e2
    have a2 := (abs_le.1 (L.be_close τ ⟨j + (Fin.rev i).1, by omega⟩ ⟨j - 1, by omega⟩)).2
    have a8 : (0 : ℝ) ≤ (Fin.rev i).1 := Nat.cast_nonneg _
    have e3 := congrArg (fun q : ℚ => (q : ℝ)) e2
    have e4 := congrArg (fun q : ℤ => (q : ℝ)) e1
    push_cast at e3 e4 a2
    unfold kaR
    linarith
end GlobalTheory.WeightRows
