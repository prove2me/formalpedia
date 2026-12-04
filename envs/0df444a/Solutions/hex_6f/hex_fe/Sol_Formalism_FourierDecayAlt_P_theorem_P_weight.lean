-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.theorem_P_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:19:54.998721+00:00
-- url     : https://prove2.me/submissions/7be5e4e4-7a4c-4c4d-9662-b5be37249f3d

import Mathlib
import Definitions.hex_57.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhoAntitoneOfInterlacing
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a9.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueForm
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_e0.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelWordsAssemble
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_1c.hex_6e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PolyInMul
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Theorems.hex_11.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx3_F_level_unique
import Theorems.hex_8f.hex_d6.Thm_Formalism_FourierDecayAlt_P_MAx3_F_cutWord_of
import Theorems.hex_c0.hex_29.Thm_Formalism_FourierDecayAlt_P_MAx3_F_ixOf_iotaOf
import Theorems.hex_09.hex_49.Thm_Formalism_FourierDecayAlt_P_MAx3_F_Xw_eq
import Theorems.hex_39.hex_a1.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_Xw_eq
import Theorems.hex_74.hex_5b.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_Xw_rep
import Theorems.hex_a6.hex_fb.Thm_Formalism_FourierDecayAlt_P_MAx3_PG_term_integrable
import Theorems.hex_55.hex_64.Thm_Formalism_FourierDecayAlt_P_MAx3_PG_sum_iota_real
import Theorems.hex_68.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx3_PG_sum_cast
import Theorems.hex_47.hex_70.Thm_Formalism_FourierDecayAlt_P_MAx3_PG_ju_chiJ
import Theorems.hex_7d.hex_bf.Thm_Formalism_FourierDecayAlt_P_MAx3_PG_lhs_term
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_bc.hex_01.Thm_Formalism_FourierDecayAlt_P_analytic_laws
import Theorems.hex_33.hex_da.Thm_Formalism_FourierDecayAlt_P_model_frame_analytic
import Theorems.hex_09.hex_43.Thm_Formalism_FourierDecayAlt_P_sites_admissible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr MeasureTheory Formalism.FourierDecayAlt.P.MAx3.PG
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.MA.ThmPGw := by
  intro P l L j lam α β Lb c Ntot hH N Y hN hB ε hε
  obtain ⟨⟨hOK, hl1, hlk, hML, hu, hu', hαβ, hcut⟩, hD, hA, hE, hN1, -⟩ := id hH
  have hTTp : 0 < P.TT := mul_pos hOK.T_pos hOK.T'_pos
  have hLaw := analytic_laws P.r P.TT hTTp.le
  have hcw : M.CutWord P l (wordP (List.ofFn Y)) := MAx3.F.cutWord_of hH c (List.ofFn Y) hB (by simpa using hN)
  obtain ⟨L', hL', -, -, hFC⟩ := model_frame_analytic P hOK l hl1 hlk
  have hLL := MAx3.F.level_unique P (DQ P) L' L hL' hML
  subst hLL
  have hFCw := hFC (Fin (List.ofFn Y).length) (wordP (List.ofFn Y)) hcw
  have hS := sites_admissible P (DQ P) hLaw l
  have hFr : ∀ w' : List ℝ, M.CutWord P l (wordP w') → IsFrame L' (ofWord L' (startM P (DQ P) l) (wordP w')) :=
    fun w' h => (hFC _ _ h).1
  set cs0 : Ix (Fin (List.ofFn Y).length) → M.Ty P → ℂ := fun e π => cs (M.x0 P l π) (M.qC P) (wordP (List.ofFn Y)) e
    with hcs0
  have hcs : ∀ e π, (cs0 e π).im = 0 := fun e π => (hFCw.2.2.2 e π).2
  have hXw := MAx3.F.Xw_eq hML hS hFr (chiJ P j c ε) (List.ofFn Y) hcw
  obtain ⟨𝒳, h𝒳, hX𝒳⟩ := MAx3.I4.Xw_rep hML hLaw l (chiJ P j c ε) (List.ofFn Y)
  have hlen : (List.ofFn Y).length = N := List.length_ofFn

  have hcomp : ∀ (e : Ix (Fin (List.ofFn Y).length)) (π : M.Ty P) (q : Qp P.r P.TT),
      Xw P l L' (ju P (chiJ P j c ε)) (List.ofFn Y) q (iotaOf P _ e π) =
        evQ P (actA P (gRing P l L' Y e) (chiJ P j c ε) π) q := by
    intro e π q
    have := hXw (iotaOf P _ e π) q
    rw [MAx3.G.ixOf_iotaOf] at this
    exact this
  have hcomp' : ∀ (e : Ix (Fin (List.ofFn Y).length)) (π : M.Ty P) (q : Qp P.r P.TT),
      evQ P (actA P (𝒳 e) (chiJ P j c ε) π) q = evQ P (actA P (gRing P l L' Y e) (chiJ P j c ε) π) q := by
    intro e π q
    have := hX𝒳 q (iotaOf P _ e π)
    rw [MAx3.G.ixOf_iotaOf] at this
    rw [← this, hcomp]

  have hint : ∀ e π, Integrable (fun q => Wq P q ^ (List.ofFn Y).length * (cs0 e π).re *
      ‖evQ P (actA P (gRing P l L' Y e) (chiJ P j c ε) π) q‖ ^ 2) (mu0 P.r P.TT) := by
    intro e π
    have h := term_integrable hTTp hML hLaw j c ε hε hD (N := (List.ofFn Y).length) (by omega) (h𝒳 e) (cs0 e π).re π
    have e2 : ∀ q, Wq P q ^ (List.ofFn Y).length * (cs0 e π).re * ‖evQ P (actA P (𝒳 e) (chiJ P j c ε) π) q‖ ^ 2 =
        Wq P q ^ (List.ofFn Y).length * (cs0 e π).re *
          ‖evQ P (actA P (gRing P l L' Y e) (chiJ P j c ε) π) q‖ ^ 2 := fun q => by rw [hcomp' e π q]
    exact h.congr (Filter.Eventually.of_forall e2)

  have hLHS : formDF P l L' j c Y ε = ∑ e, ∑ π, ∫ q, Wq P q ^ (List.ofFn Y).length * (cs0 e π).re *
      ‖evQ P (actA P (gRing P l L' Y e) (chiJ P j c ε) π) q‖ ^ 2 ∂mu0 P.r P.TT := by
    unfold formDF
    have hd : dRing P l L' Y = (wt L' : SlopeTestRemainingChoices (Fin (List.ofFn Y).length) (A P (DQ P))) ^ (List.ofFn Y).length *
        Matrix.diagonal (fun e => kap P (DQ P) (cs0 e)) := by
      unfold dRing frW
      rw [hFCw.2.2.1]
    rw [hd, Complex.re_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold ipA
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [lhs_term hTTp hML hLaw cs0 hcs (gRing P l L' Y) (chiJ P j c ε) e π, Complex.ofReal_re]

  have hRHS : ∀ ω : Qp P.r P.TT, LE.sq (baseQ P) (((sysQ P l L' j lam α β Lb c Ntot).fam N).dw Y)
      (((sysQ P l L' j lam α β Lb c Ntot).fam N).gw Y
        (LE.mulF (baseQ P) (c.sc ε 1) ((sysQ P l L' j lam α β Lb c Ntot).fam N).u)) ω =
      ∑ e, ∑ π, Wq P ω ^ (List.ofFn Y).length * (cs0 e π).re *
        ‖evQ P (actA P (gRing P l L' Y e) (chiJ P j c ε) π) ω‖ ^ 2 := by
    intro ω
    unfold LE.sq
    show ∑ i : Iota P N, (Wq P ω ^ N * (cs (M.x0 P l (ixOf P _ (cast (iota_len P N Y) i)).2) (M.qC P)
        (wordP (List.ofFn Y)) (ixOf P _ (cast (iota_len P N Y) i)).1).re) *
        ‖Xw P l L' (LE.mulF (baseQ P) (c.sc ε 1) (ju P j)) (List.ofFn Y) ω (cast (iota_len P N Y) i)‖ ^ 2 = _
    rw [← ju_chiJ, sum_cast Y (fun i' => (Wq P ω ^ N * (cs (M.x0 P l (ixOf P _ i').2) (M.qC P)
        (wordP (List.ofFn Y)) (ixOf P _ i').1).re) * ‖Xw P l L' (ju P (chiJ P j c ε)) (List.ofFn Y) ω i'‖ ^ 2)]
    rw [← sum_iota_real (P := P) (fun e π => Wq P ω ^ (List.ofFn Y).length * (cs0 e π).re *
        ‖evQ P (actA P (gRing P l L' Y e) (chiJ P j c ε) π) ω‖ ^ 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hW : Wq P ω ^ N = Wq P ω ^ (List.ofFn Y).length := by rw [hlen]
    rw [← hcomp, MAx3.G.iotaOf_ixOf, hW]
  calc formDF P l L' j c Y ε = _ := hLHS
    _ = ∫ ω, ∑ e, ∑ π, Wq P ω ^ (List.ofFn Y).length * (cs0 e π).re *
          ‖evQ P (actA P (gRing P l L' Y e) (chiJ P j c ε) π) ω‖ ^ 2 ∂mu0 P.r P.TT := by
        rw [integral_finsetSum _ (fun e _ => integrable_finsetSum _ fun π _ => hint e π)]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [integral_finsetSum _ fun π _ => hint e π]
    _ = _ := (integral_congr_ae (Filter.Eventually.of_forall hRHS)).symm
end Formalism.FourierDecayAlt.P
