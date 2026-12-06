-- Prove2me | solution 1 for GlobalTheory.RunWeightTest.main
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:02:20.053796+00:00
-- url     : https://prove2.me/submissions/0e92fc7e-c3df-4f14-9ca9-95dc75be7621

import Mathlib
import Definitions.hex_2c.hex_03.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_OEOsInjective
import Definitions.hex_03.hex_74.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ThetaMemLattice
import Definitions.hex_93.hex_06.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EntriesOfGaps
import Theorems.hex_c1.hex_cb.Thm_Formalism_MainNotions_DIV_Cons_kaWt_n
import Theorems.hex_d4.hex_e1.Thm_GlobalTheory_DepthBoundTest_dimY_eq_flag
import Theorems.hex_96.hex_4d.Thm_GlobalTheory_DepthBoundTest_two_sq_le_last
import Theorems.hex_e7.hex_67.Thm_GlobalTheory_RunWeightTest_isL_lWt
import Theorems.hex_6d.hex_e8.Thm_P2M_GlobalTheory_RunWeightTest_isF__fWt_d20b32c765fa

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RunWeightTest
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons
variable {D : D7} {j : ℕ}
variable {L : SizeData₂ D} {P : ParameterChoice' D L}
theorem solution (Tp : ParamsT D L P) (hK : DV.KapDef D) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) :
    WeightAlgebra.IsL D (kaR Tp hK j) (lR Tp hK j) Tp.TO Tp.nWn ∧
      WeightAlgebra.IsF' (kaR Tp hK j) (lR Tp hK j) (fR Tp hK j) Tp.TO Tp.nP ∧
      kaR Tp hK j = WeightAlgebra.wadd (fR Tp hK j) (WeightAlgebra.wsmul Tp.TO (lR Tp hK j)) := by
  have hF : WeightAlgebra.IsF' (kaR Tp hK j) (lR Tp hK j) (fR Tp hK j) Tp.TO Tp.nP := isF'_fWt _ _ _ _ _ _
  refine ⟨isL_lWt _ _ _ _ fun τ i hi => ?_, hF, ?_⟩
  · have ha := GlobalTheory.DepthBoundTest.two_sq_le_last Tp hK ⟨h1, h2⟩ τ i hi
    have hd : WeightFamilies.dimY D j = Tp.Dp := by rw [GlobalTheory.DepthBoundTest.dimY_eq_flag ⟨h1, h2⟩, Tp.Dp_eq]
    have hc : (((WeightFamilies.dimY D j : ℕ) : ℤ) + 2) * Tp.nWn + 2 * D.R.r ≤ Tp.TO := by
      rw [hd]; exact_mod_cast Tp.TO_nW
    have : (0 : ℤ) ≤ Tp.TO := by positivity
    nlinarith
  · have hn : (kaR Tp hK j).n = Tp.nP + Tp.TO * Tp.nWn := by
      rw [← Tp.split]; exact kaWt_n D hK _ j
    have hP : (kaR Tp hK j).aP = fun τ i => (fR Tp hK j).aP τ i + Tp.TO * (lR Tp hK j).aP τ i := by
      funext τ i; have := hF.2.1 τ i; zify; linarith
    have hM : (kaR Tp hK j).aM = fun τ i => (fR Tp hK j).aM τ i + Tp.TO * (lR Tp hK j).aM τ i := by
      funext τ i; have := hF.2.2 τ i; zify; linarith
    have ext : ∀ w w' : WeightFamilies.Wt D j, w.aP = w'.aP → w.aM = w'.aM → w.n = w'.n → w = w' := by
      rintro ⟨⟩ ⟨⟩ h h' h''
      simp only at h h' h''
      subst h h' h''
      rfl
    exact ext _ _ hP hM hn
