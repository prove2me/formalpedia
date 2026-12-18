-- Prove2me | solution 1 for GlobalTheory.CovHt.Link.le_recVals_of_finN_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T02:43:07.40006+00:00
-- url     : https://prove2.me/submissions/c55ab461-ab47-4421-8f74-05a41cbb9681

import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_51.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DrAtNonneg
import Definitions.hex_a6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionIntegralReductionDvrStatement
import Definitions.hex_bf.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePlaceNormBoundIntegralStatement
import Definitions.hex_5b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivativeBoundAllPointsStatement
import Definitions.hex_29.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspSectionValuationBoundPrime
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_80.hex_e1.Thm_Formalism_G0_WalkSharpP_le_top
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_87.hex_1d.Thm_Formalism_L2_Pj_nval_zero
import Theorems.hex_b0.hex_8f.Thm_Formalism_MainNotions_N_TwAll_nval_zero
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5b.hex_a0.Thm_GlobalTheory_AllWt_liesOff_iff
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_a5.hex_be.Thm_GlobalTheory_CompHt_IsImageDeg_pos
import Theorems.hex_50.hex_e6.Thm_GlobalTheory_GLq_LabelModel_pos
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_de.hex_cf.Thm_GlobalTheory_T_derivative_bound_all_points
import Theorems.hex_43.hex_26.Thm_GlobalTheory_T_finite_place_norm_bound_integral
import Theorems.hex_57.hex_cc.Thm_GlobalTheory_T_section_integral_reduction_dvr
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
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
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
open AlgebraicGeometry CategoryTheory
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link
namespace GlobalTheory.CovHt.Link
theorem _root_.solution : Hypotheses2 → HypothesesH → ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (Φ : s.Flag) (k : s.Comp) (Z : Comp s.Xo κ.c), Over Φ k Z → ∀ (la : AllWt.Weight S.Dw) (g : Rul s.Xo κ.c), g ∈ secZ s.Xo κ.c (exOf S.Dw la 0) → g ∈ suppOn Z → (Φ.C k).val g ∈ (Φ.C k).Y.H0 ((Φ.C k).Lw la) → ∀ (pl : HeightOneSpectrum (𝓞 κ.c.F)) (p : ℕ), p.Prime → (p : 𝓞 κ.c.F) ∈ pl.asIdeal → ∀ a : ℝ, (∀ v : HeightOneSpectrum (𝓞 D.what₂.LL), (p : 𝓞 D.what₂.LL) ∈ v.asIdeal → ∀ e y, finN Φ k la v e y ((Φ.C k).val g) ≤ NumberField.HeightOneSpectrum.adicAbv D.what₂.LL v (p : D.what₂.LL) ^ a) → ∀ w ∈ (recVals s.Xo κ.c).1 pl, (((vLa pl (p : κ.c.F) : ℝ) * a : ℝ) : EReal) ≤ w g := by
  intro h2 hH D A N j S κ s Φ k Z hO la g hg hs hv pl p hp hpl a hb w hw
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨⟨q, T, io, e, ho, y, hy, η, hη, rfl⟩, rfl⟩ := hw
  show (((vLa pl (p : κ.c.F) : ℝ) * a : ℝ) : EReal) ≤ nval T.V e (evI y g)
  letI := io.toAlgebra
  by_cases hZ : AllWt.LiesOn Z y.1
  · obtain ⟨x, hx⟩ := GlobalTheory.T.section_integral_reduction_dvr h2 hH D A N j S κ s Φ k Z hO la g hg hv pl p hpl T io e ho y hy hZ
    refine hx a ?_
    refine GlobalTheory.T.derivative_bound_all_points h2 hH D A N j S κ s Φ k la _ hv p _ (Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _) ?_ x
    exact GlobalTheory.T.finite_place_norm_bound_integral h2 hH D A N j S κ s Φ k la _ hv p a hb
  · have h0 : evI y g = 0 := hs T.Fr y.1 ((liesOff_iff Z y.1).2 hZ)
    rw [h0, nval_zero]
    exact le_top
end GlobalTheory.CovHt.Link
