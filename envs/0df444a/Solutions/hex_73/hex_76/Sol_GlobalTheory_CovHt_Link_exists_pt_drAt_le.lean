-- Prove2me | solution 1 for GlobalTheory.CovHt.Link.exists_pt_drAt_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T01:58:02.359632+00:00
-- url     : https://prove2.me/submissions/260a2d53-197d-4dc2-93f5-bde11a70a51e

import Mathlib
import Definitions.hex_51.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DrAtNonneg
import Definitions.hex_48.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicEmbeddingOfDvrStatement
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticSectionPadicBoundStatement
import Definitions.hex_54.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionIntegralReductionDvr
import Theorems.hex_8b.hex_03.Thm_GlobalTheory_CovHt_Link_IntPt_vLa_pos
import Theorems.hex_0b.hex_e4.Thm_Formalism_FourierDecayAlt_P_DiscFubiniVolume_hp1
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_80.hex_e1.Thm_Formalism_G0_WalkSharpP_le_top
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_a4.hex_bc.Thm_Formalism_L2_Pj_nval_of_ne
import Theorems.hex_87.hex_1d.Thm_Formalism_L2_Pj_nval_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b0.hex_8f.Thm_Formalism_MainNotions_N_TwAll_nval_zero
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_c9.hex_4d.Thm_GlobalTheory_EX_PairWin_one_lt
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_SymLin_Rep_out
import Theorems.hex_e2.hex_e8.Thm_GlobalTheory_T_arithmetic_section_padic_bound
import Theorems.hex_4f.hex_08.Thm_GlobalTheory_T_padic_embedding_of_dvr
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
open AlgebraicGeometry CategoryTheory
set_option autoImplicit false
noncomputable section
open GlobalTheory.CovHt.Link.IntPt
namespace GlobalTheory.CovHt.Link
theorem _root_.solution : Hypotheses2 → HypothesesH → ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (Φ : s.Flag) (k : s.Comp) (Z : Comp s.Xo κ.c), Over Φ k Z → ∀ (la : AllWt.Weight S.Dw) (g : Rul s.Xo κ.c), g ∈ secZ s.Xo κ.c (exOf S.Dw la 0) → (Φ.C k).val g ∈ (Φ.C k).Y.H0 ((Φ.C k).Lw la) → ∀ (pl : HeightOneSpectrum (𝓞 κ.c.F)) (p : ℕ) [Fact p.Prime], (p : 𝓞 κ.c.F) ∈ pl.asIdeal → ∀ (T : CDVR) (io : κ.c.F →+* T.Fr) (e : ℕ), OverLa pl T.V io e → ∀ y : IntFr s.Xo κ.c T io, T.FinRes → (letI := io.toAlgebra; AllWt.LiesOn Z y.1) → ∃ x : Sp ℂ_[p] ⟶ (Φ.C k).Y.X, ∀ r : ℝ, drAt Φ k la p x ((Φ.C k).val g) ≤ (p : ℝ) ^ (-r) → (((vLa pl (p : κ.c.F) : ℝ) * r : ℝ) : EReal) ≤ nval T.V e (evI y g) := by
  intro h2 hH D A N j S κ s Φ k Z hZ la g hg hv pl p _ hp T io e ho y hf hy
  obtain ⟨jm, hj⟩ := GlobalTheory.T.padic_embedding_of_dvr pl p hp T io e ho hf
  obtain ⟨x, hx⟩ := GlobalTheory.T.arithmetic_section_padic_bound h2 hH D A N j S κ s Φ k Z hZ la g hg hv pl p hp T io e ho y hf hy jm hj
  refine ⟨x, fun r hr => ?_⟩
  rw [hx] at hr
  by_cases hz : evI y g = 0
  · rw [hz, nval_zero]; exact le_top
  rw [nval_of_ne hz, hj _ hz] at *
  have hvp := vLa_pos pl p hp
  have hpo : vV T.V (io (p : κ.c.F)) = (e : ℤ) * vLa pl (p : κ.c.F) := ho.2 _
  have he : (0 : ℝ) < e := by exact_mod_cast ho.1
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hle : -((vV T.V (evI y g) : ℝ) / (vV T.V (io (p : κ.c.F)) : ℝ)) ≤ -r :=
    (Real.rpow_le_rpow_left_iff hp1).1 hr
  rw [hpo] at hle
  push_cast at hle
  have hv0 : (0 : ℝ) < (vLa pl (p : κ.c.F) : ℝ) := by exact_mod_cast hvp
  have : r ≤ (vV T.V (evI y g) : ℝ) / ((e : ℝ) * (vLa pl (p : κ.c.F) : ℝ)) := by linarith
  rw [le_div_iff₀ (by positivity)] at this
  apply EReal.coe_le_coe_iff.2
  rw [le_div_iff₀ he]
  nlinarith
end GlobalTheory.CovHt.Link
