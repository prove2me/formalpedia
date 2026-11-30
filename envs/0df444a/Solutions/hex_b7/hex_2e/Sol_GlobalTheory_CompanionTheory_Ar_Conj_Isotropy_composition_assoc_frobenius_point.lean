-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Conj.Isotropy.composition_assoc_frobenius_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:25:43.084906+00:00
-- url     : https://prove2.me/submissions/17bc46e7-5dcc-4fc1-aa50-fe594bf58e06

import Mathlib
import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_6e.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_ConstantCoeffEv
import Definitions.hex_46.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalBilinearTermProductStatement
import Definitions.hex_ac.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowerSeriesPowPFrobeniusStatement
import Definitions.hex_66.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MultiplicationByPFactorsFrobeniusStatement
import Definitions.hex_b9.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowOneSeriesPFormulaStatement
import Definitions.hex_ff.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowTwoSymplecticRelationStatement
import Definitions.hex_a5.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowOnePowTwoCommutationStatement
import Definitions.hex_ff.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlphaBetaAdjointExact
import Theorems.hex_ea.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Isotropy_cz_single
import Theorems.hex_fc.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Isotropy_ptPow_noConst
import Theorems.hex_7f.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Isotropy_composition_frobenius_point
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_3e.hex_a0.Thm_GlobalTheory_FormalSeries_jacobian_X
import Theorems.hex_3d.hex_4e.Thm_GlobalTheory_FormalSeries_jacobian_apply
import Theorems.hex_7b.hex_43.Thm_GlobalTheory_GaugeAdjoint_ev_ev
import Theorems.hex_a1.hex_e5.Thm_PositivityTheory_HtPt_Ca_ev_ev
import Theorems.hex_65.hex_7d.Thm_PositivityTheory_HtPt_Cb_scl_apply
import Theorems.hex_1f.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_TB_ChartChgPfTP_ev_ev
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_27.hex_f0.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_ev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FormalCalc.formalExp_zero
attribute [local simp] GlobalTheory.FormalCalc.formalLog_one
attribute [local simp] GlobalTheory.FormalSeries.jacobian_X
attribute [local simp] GlobalTheory.FormalSeries.jacobian_apply
attribute [local simp] PositivityTheory.HtPt.Cb.scl_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Conj.Isotropy
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB.LogPf GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
variable {R : Type} [CommRing R] {d : ℕ}
local notation "P₀" => pt R (n := 2) d 0
local notation "P₁" => pt R (n := 2) d 1
namespace GlobalTheory.CompanionTheory.Ar.Conj.Isotropy
theorem _root_.solution {V : Pt R 1 d} {p n : ℕ} (hp : p ≠ 0) {a : Pt R n d}
    (ha : ∀ i, constantCoeff (a i) = 0) :
    comp1 (comp1 V (ptPow R d p 0)) a = comp1 V (fun i => a i ^ p) := by
  funext i
  simp only [comp1]
  rw [ev_ev (cz_single ha) (cz_single (ptPow_noConst hp 0))]
  congr 1
  funext j l
  fin_cases j
  exact congrFun (composition_frobenius_point ha) l
end GlobalTheory.CompanionTheory.Ar.Conj.Isotropy
