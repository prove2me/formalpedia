-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Conj.IsoAlpha.am_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:02:45.587661+00:00
-- url     : https://prove2.me/submissions/02deb4fc-c595-4486-b875-790e5049af51

import Mathlib
import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_46.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalBilinearTermProductStatement
import Definitions.hex_ac.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowerSeriesPowPFrobeniusStatement
import Definitions.hex_78.hex_46.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsoPowOneLawFormulaStatement
import Definitions.hex_d1.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalIsomorphismTransportStatement
import Definitions.hex_07.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalLinearTermCompositionStatement
import Definitions.hex_66.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MultiplicationByPFactorsFrobeniusStatement
import Definitions.hex_b9.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowOneSeriesPFormulaStatement
import Definitions.hex_d7.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlphaBetaIsomorphismTransport
import Theorems.hex_6b.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsoAlpha_cc_pt
import Theorems.hex_97.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsoAlpha_composition_identity_point_right
import Theorems.hex_3e.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsoAlpha_cc_ptPow
import Theorems.hex_b5.hex_88.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsoAlpha_cc_frobPt
import Theorems.hex_72.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsoAlpha_lin_frobPt
import Theorems.hex_2e.hex_18.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsoAlpha_frobenius_point_commutes_composition
import Theorems.hex_22.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsoAlpha_E_E
import Theorems.hex_86.hex_ca.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Conj_IsoAlpha_E_eq_ptPow__ac8db724e644
import Theorems.hex_95.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsoAlpha_axOne_E
import Theorems.hex_eb.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsoAlpha_bil_E
import Theorems.hex_cd.hex_3d.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsoAlpha_bil_E_ptPow
import Theorems.hex_1f.hex_fd.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsoAlpha_bil_mul
import Theorems.hex_e2.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsoAlpha_axOne_pow
import Theorems.hex_85.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsoAlpha_bil_pow
import Theorems.hex_94.hex_fa.Thm_GlobalTheory_CompanionTheory_Ar_Conj_germ_comp1_zero_point_left
import Theorems.hex_ca.hex_e5.Thm_GlobalTheory_CompanionTheory_Ar_Conj_lin_pt_eq_one
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_3e.hex_a0.Thm_GlobalTheory_FormalSeries_jacobian_X
import Theorems.hex_3d.hex_4e.Thm_GlobalTheory_FormalSeries_jacobian_apply
import Theorems.hex_95.hex_b4.Thm_GlobalTheory_T_iso_pow_one_law_formula
import Theorems.hex_fe.hex_bd.Thm_GlobalTheory_T_multiplication_by_p_factors_frobenius
import Theorems.hex_09.hex_58.Thm_GlobalTheory_T_pow_one_series_p_formula
import Theorems.hex_65.hex_7d.Thm_PositivityTheory_HtPt_Cb_scl_apply
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_ca.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_cc_pt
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
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Conj.IsoAlpha
variable {R : Type} [CommRing R] {d : ℕ}
variable {O : Type} [CommRing O] [StarRing O] (p : ℕ) [Fact p.Prime] [CharP R p]
variable {B B₂ : FB R d O} {φ ψ : Pt R 1 d} {lam : PS R 2 d}
namespace GlobalTheory.CompanionTheory.Ar.Conj.IsoAlpha
theorem _root_.solution (h : IsIso B B₂ φ ψ lam) :
    am B₂ p + (hw B₂ p).transpose * bil lam 1 1 =
      ((lin φ 1).map (· ^ p)).transpose * am B p * lin φ 1 := by
  obtain ⟨V₂, cV₂, eV₂, lV₂⟩ := GlobalTheory.T.multiplication_by_p_factors_frobenius R p d O B₂
  obtain ⟨g₂, ax₂, e₂, b₂⟩ := GlobalTheory.T.pow_one_series_p_formula R p d O B₂
  obtain ⟨g, ax, e, b⟩ := GlobalTheory.T.pow_one_series_p_formula R p d O B
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.2 hp
  have cPw : ∀ i, constantCoeff (ptPow R d p (0 : Fin 1) i) = 0 := cc_ptPow hp 0
  have cI : ∀ i, constantCoeff ((pt R d 0 : Pt R 1 d) i) = 0 := cc_pt 0
  have cF : ∀ i, constantCoeff (frobPt p φ i) = 0 := cc_frobPt p h.c₁
  have key := GlobalTheory.T.iso_pow_one_law_formula R d O B B₂ φ ψ lam p h
  have r1 : pow1 B₂ p = E (ptPow R d p (0 : Fin 1)) (pt R d 0) g₂ := by rw [e₂, E_eq_ptPow']
  have r2 : ev (n := 2) ![comp1 (B₂.A.act (p : O)) (pt R d 0), pt R d 1] lam =
      E (ptPow R d p (0 : Fin 1)) (pt R d 0) (E V₂ (pt R d 0) lam) := by
    rw [E_E cPw cI cV₂ cI, composition_identity_point_right, ← eV₂]
    unfold E
    rw [germ_comp1_zero_point_left _ (cc_pt 1)]
  have r3 : ev (n := 2) ![comp1 φ (pt R d 0), comp1 φ (pt R d 1)] (pow1 B p) =
      E (ptPow R d p (0 : Fin 1)) (pt R d 0) (E (frobPt p φ) φ g) := by
    change E φ φ (pow1 B p) = _
    rw [e, ← E_eq_ptPow', E_E h.c₁ h.c₁ cPw cI, E_E cPw cI cF h.c₁, frobenius_point_commutes_composition p h.c₁,
      germ_comp1_zero_point_left _ h.c₁, composition_identity_point_right]
  rw [r1, r2, r3] at key
  have a1 := axOne_E cPw cI ax₂
  have aL := axOne_E cV₂ cI h.ax
  have a2 := axOne_E cPw cI aL
  have aG := axOne_E cF h.c₁ ax
  have a3 := axOne_E cPw cI aG
  have k := congrArg (fun f => bil f p 1) key
  have z : p • bil lam p 1 = 0 := by
    ext i j
    simp [nsmul_eq_mul, CharP.cast_eq_zero R p]
  beta_reduce at k
  rw [bil_mul a1 a2, bil_mul (axOne_pow h.ax p) a3, bil_E_ptPow hp1 ax₂, bil_E_ptPow hp1 aL,
    bil_E_ptPow hp1 aG, bil_pow h.ax hp, z, zero_add, bil_E cV₂ cI h.ax, bil_E cF h.c₁ ax, lV₂, b₂, b,
    lin_frobPt, lin_pt_eq_one, mul_one] at k
  exact k
end GlobalTheory.CompanionTheory.Ar.Conj.IsoAlpha
