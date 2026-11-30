-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__gramProductG0_le_height_41702daac88f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:09:39.26246+00:00
-- url     : https://prove2.me/submissions/3a0e01d8-1904-4999-b23c-71065337d4ca

import Definitions.hex_71.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsFibres
import Definitions.hex_c2.hex_e9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsCnt
import Definitions.hex_29.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm
import Definitions.hex_70.hex_1d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsSiz
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_f4.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsLab
import Theorems.hex_b3.hex_99.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_gg_eq_3bf95d2276bb
import Theorems.hex_c3.hex_23.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_Gz_pos_c9e4638eaf3d
import Theorems.hex_52.hex_fb.Thm_P2M_Formalism_MainNotions_BridgeLemma__two_le_gg_of_count_hypotheses_42c126c4a580
import Theorems.hex_e6.hex_ec.Thm_Formalism_MainNotions_BridgeLemma_d_rdE_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_8e.hex_17.Thm_P2M_Formalism_MainNotions_BridgeLemma__gramProductG0_equiv_invariant_48b8da2a4125
import Theorems.hex_a2.hex_0c.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_HHZ_inv_c44b14a999b6
import Theorems.hex_82.hex_8f.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_isTermF_e8d194d58e81


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution {C' Cl Cg cb Cu cT CT C0 A c : ℝ} (hH : Cnt.Hyp D large₂ u u' C' Cl Cg cb Cu cT CT C0 A)
    (hHH : UnitaryVolumeMass.stHH D large₂ u u' C' Cl Cg cb Cu cT CT C0 A c) (hT : TermPtsTie X Y)
    {Z : GramM D} (hZ : wordPairGramGood X u u' large₂ c Z) : wordPairGramProduct D u u' Z ≤ HHZ D large₂.sc.b c Z := by
  obtain ⟨t, hG, hrel, hE, _⟩ := hZ
  rw [gramProductG0_equiv_invariant hE, rows_HHZ_inv hE]
  have hR : RelZ D (ZhatL (lf D Y.F0) (X.fl' t)) := by
    have h := X.pt_cell t hG hrel
    rw [Y.fl_eq t] at h
    exact ⟨_, h⟩
  obtain ⟨_, h2, _⟩ := hHH hH Y.F0 Y.flag_e_eq_hyperbolic Y.formsAtZero (X.abelian₂ t) (Y.isRows.1 _ (Y.Lam_mem t)) (X.fl' t)
    (rows_isTermF Y t hG) hR
  rw [← Y.fl_eq t] at h2
  have hg := two_le_gg_of_count_hypotheses hH.1
  rw [rows_gg_eq] at hg
  have hp : ∀ τ, 0 < Gz D (Tu D u) (Tu D u') (termGramMatrix X t) τ := fun τ => rows_Gz_pos Y hT (d_rdE_pos hH.1) t hG hrel τ
  have h3 : ∏ τ, Gz D (Tu D u) (Tu D u') (termGramMatrix X t) τ ≤ HHZ D large₂.sc.b c (termGramMatrix X t) :=
    le_trans (Finset.prod_le_prod (fun τ _ => (hp τ).le) fun τ _ => le_max_right _ _) h2
  unfold wordPairGramProduct
  have h4 : ((gS D : ℝ)⁻¹) ^ (D.R.m * D.R.f) ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  calc (∏ τ, Gz D (Tu D u) (Tu D u') (termGramMatrix X t) τ) * ((gS D : ℝ)⁻¹) ^ (D.R.m * D.R.f)
      ≤ (∏ τ, Gz D (Tu D u) (Tu D u') (termGramMatrix X t) τ) * 1 :=
        mul_le_mul_of_nonneg_left h4 (Finset.prod_nonneg fun τ _ => (hp τ).le)
    _ ≤ _ := by rw [mul_one]; exact h3
end Formalism.MainNotions.BridgeLemma₂
