-- Prove2me | solution 1 for GlobalTheory.FockLetters.exists_letters_harm_mem_HHa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:30:17.380485+00:00
-- url     : https://prove2.me/submissions/8c7c0939-9529-4f28-989a-e4b69e86236e

import Mathlib
import Definitions.hex_76.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsInertTop
import Definitions.hex_49.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TauPsiApply
import Definitions.hex_06.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockDeltaBasePolynomialStatement
import Definitions.hex_48.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockActionBasePolynomialStatement
import Definitions.hex_ef.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLettersHarmMemHHa
import Theorems.hex_d8.hex_f9.Thm_GlobalTheory_FockLetters_le_of_good
import Theorems.hex_aa.hex_be.Thm_GlobalTheory_FockLetters_antitone_of_good
import Theorems.hex_42.hex_6a.Thm_GlobalTheory_FockLetters_isLetters_letterEquiv
import Theorems.hex_27.hex_2e.Thm_GlobalTheory_FockLetters_mem_HHa_of_mem_rowHighest
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_e1.hex_90.Thm_GlobalTheory_T_fock_action_base_polynomial
import Theorems.hex_10.hex_df.Thm_GlobalTheory_T_fock_delta_base_polynomial
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.ExportSeries (Base Twist Weight PairRep GLR detChar detFam fockGL harm harmLat IsCoefRing finPt series idem)
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SingleDatum
set_option synthInstance.maxHeartbeats 400000
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.FockLetters
namespace GlobalTheory.FockLetters
theorem _root_.solution : ∀ (D : D7) (H : Geo.Tor.Host D.host.E) (Dw : Datum H) (m n : ℕ) (w : Weight D n)
    (a : (D.host.E →+* ℂ) × ℕ → ℕ), w.Good → WtIs Dw w a → m = Dw.p + Dw.q →
    (∀ τ : D.host.E →+* ℂ, InPsi H τ ↔ ∃ ρ, τ = tauE D ρ) → ∃ lt : LtN Dw n ≃ FVar D m n, IsLetters Dw lt ∧
      ∀ P ∈ harm m w 1, MvPolynomial.rename lt.symm P ∈
        HHa Dw.mult n ℂ ComplexEmbedding.conjugate (InPsi H) (fun τ i => a (τ, i)) := by
  intro D H Dw m n w a hw hwt hm hΨ
  have hn := le_of_good Dw hΨ hw hwt
  obtain ⟨hx, hy⟩ := antitone_of_good Dw hΨ hw hwt
  refine ⟨letterEquiv Dw hΨ hm, isLetters_letterEquiv Dw hΨ hm, fun P hP =>
    mem_HHa_of_mem_rowHighest Dw hΨ hm hx hy ?_⟩
  obtain ⟨c, hc⟩ := GlobalTheory.T.fock_delta_base_polynomial D H Dw m n hΨ hm w a hwt hn
  induction hP using Submodule.span_induction with
  | mem x hx' =>
    obtain ⟨u, rfl⟩ := hx'
    obtain ⟨s, g, e⟩ := GlobalTheory.T.fock_action_base_polynomial D H Dw m n hΨ hm w a hwt u (w.delta m)
    rw [e, hc, MvPolynomial.C_mul', MvPolynomial.C_mul', map_smul]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (GlobalTheory.Harm.colAct_mem_rowHighest g (GlobalTheory.Harm.basePoly_mem_rowHighest hn _ _)))
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | smul r x _ h1 =>
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.rename_C, ← MvPolynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ r h1
end GlobalTheory.FockLetters
