-- Prove2me | solution 1 for Formalism.L2.SG.Pf.MainEqCut.rowGenAbstract_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:20:22.588648+00:00
-- url     : https://prove2.me/submissions/972ee778-baa5-44b7-a7a4-c4c413ccec03

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_ae.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGram
import Definitions.hex_e6.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentBlockMeasure
import Definitions.hex_4b.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictK
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_b2.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramLocPfA
import Definitions.hex_70.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramLocPfB
import Definitions.hex_6b.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqCut
import Theorems.hex_6e.hex_89.Thm_Formalism_L2_SG_Pf_MainEqCut_genT_pairSum
import Theorems.hex_76.hex_ff.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_E_blockMinorWeight_pos
import Theorems.hex_4e.hex_b3.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_E_occ_of_ne
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MainEqCut
open Finset
namespace Formalism.L2.SG.Pf.MainEqCut
theorem _root_.solution (hC : PN.ExactCores) (hCSS : PN.ClassSquaresSum) (hRFC : PN.RowFromClasses)
    (hCCS : PN.ClassCS) (hFB : PN.FirstBracket) (hSB : PN.SecondBracket) (hMG : MeanAmpGen) : RowGenAbstract := by
  intro E _ _ _ τ Rw I H H₁ _ _ _ _ _ _ X r Cl Nu N C1 C0 Aexp Pc gf cSt AAre e1 TB hexp hPc hgf hcSt hAA he1
    hAbs hClass hAmp hNorm hPts hLoc hMeas hGen hHt hTB
  obtain ⟨hStep4, hOm, hWCS, hE5⟩ := hC
  rw [← genT_pairSum]
  have hAbs' : (genT X).AbsConv := hAbs
  obtain ⟨hsum, heq⟩ := hRFC hCSS τ Rw I H H₁ (genT X) E r Cl Nu N hAbs' hClass
  rw [heq]
  have hG : 0 < (genT X).Gam1 := hAbs'.2.2
  show (genT X).Gam1 * _ ≤ (genT X).Gam1 * _
  apply mul_le_mul_of_nonneg_left _ hG.le
  apply hsum.tsum_le_of_sum_le
  intro Cs
  have hW : ∀ γ, PN.IsPt (genT X) N γ → 0 < Formalism.HermitianLatticeCounting.ExpansionTerms.blockMinorWeight γ * (Pc * N.NG γ ^ 6) := by
    intro γ hγ
    have h1 := (hHt γ hγ).1
    have := Formalism.FourierDecayAlt.P.HermitianFormNormLemmas.E.blockMinorWeight_pos γ
    positivity
  have s1 : ∀ γ, PN.IsPt (genT X) N γ → 0 < Formalism.HermitianLatticeCounting.ExpansionTerms.blockMinorWeight γ ∧ 0 ≤ N.J2loc γ ∧ 0 ≤ N.jacobianSquareBound γ ∧ 0 ≤ N.n γ ∧
      1 ≤ N.NG γ ∧ 1 ≤ N.ND γ ∧ 1 ≤ N.Hh γ := by
    intro γ hγ
    obtain ⟨L, hB, _, _, _, _, hH, _⟩ := hLoc γ hγ ∅
    refine ⟨Formalism.FourierDecayAlt.P.HermitianFormNormLemmas.E.blockMinorWeight_pos γ, hAmp.2.1 γ, (hMeas γ hγ).1, (hGen γ hγ).1, (hHt γ hγ).1, (hHt γ hγ).2.1, ?_⟩
    rw [hH]
    unfold PN.LocalNG.Htot
    exact Finset.prod_induction _ (fun x => 1 ≤ x)
      (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl (fun p _ => hB.2.1 p)
  have s2 : ∀ γ, PN.IsPt (genT X) N γ → ∀ S : Finset (Cl × Nu),
      ∑ x ∈ S, N.a2 x.1 γ x.2 ≤ 1 * N.Hh γ ^ PN.e7 C1 C0 r * N.ngen γ := by
    intro γ hγ S
    obtain ⟨L, hB, hZ, hMR, hU, ha, hH, hn⟩ := hLoc γ hγ S
    have := hMG Cl Nu L C1 C0 r hB hZ hMR hU S
    rw [Finset.sum_congr rfl ha, hH, hn, one_mul]
    exact this
  refine hCCS hWCS Cl (PN.Pts E r × Nu) H₁ (fun c x => PN.grp (genT X) N c x.1 x.2)
    (fun x => Formalism.HermitianLatticeCounting.ExpansionTerms.blockMinorWeight x.1 * (Pc * N.NG x.1 ^ 6))
    (fun c x => N.a2 c x.1 x.2 * N.J2loc x.1) _ _ (by positivity) ?_ ?_ ?_ ?_ Cs
  · intro c j hj
    exact hW j.1 ⟨c, j.2, Formalism.FourierDecayAlt.P.HermitianFormNormLemmas.E.occ_of_ne (genT X) N c j.1 j.2 hj⟩
  · intro c j
    exact hAmp.2.2 c j.1 j.2
  · intro c T hT
    refine hFB (PN.Pts E r) Nu Formalism.HermitianLatticeCounting.ExpansionTerms.blockMinorWeight (fun γ => Pc * N.NG γ ^ 6) (PN.Occ (genT X) N c) _
      (fun γ => Formalism.FourierDecayAlt.P.HermitianFormNormLemmas.E.blockMinorWeight_pos γ) ?_ ?_ ?_ T
      (fun x hx => Formalism.FourierDecayAlt.P.HermitianFormNormLemmas.E.occ_of_ne (genT X) N c x.1 x.2 (hT x hx))
    · intro γ ν hο
      have h1 := (hHt γ ⟨c, ν, hο⟩).1
      positivity
    · intro γ S hS
      exact hNorm c γ S hS
    · intro S hS
      refine hE5 E r S (fun γ hγ => ?_)
      obtain ⟨ν, hν⟩ := hS γ hγ
      exact hPts γ ⟨c, ν, hν⟩
  · intro T hT
    have key := hSB Cl (PN.Pts E r) Nu (PN.IsPt (genT X) N) N.a2 Formalism.HermitianLatticeCounting.ExpansionTerms.blockMinorWeight N.J2loc N.jacobianSquareBound N.n N.NG N.ND
      N.Hh N.ngen 1 cSt AAre e1 gf Pc TB (PN.e7 C1 C0 r) (PN.eN r) Aexp
      zero_le_one hcSt hAA he1 hgf hPc.le hexp hAmp.1 s1 s2 (fun γ hγ => (hMeas γ hγ).2)
      (fun γ hγ => (hGen γ hγ).2) (fun γ hγ => (hHt γ hγ).2.2) hTB T
      (fun x hx => ⟨x.1, x.2.2, Formalism.FourierDecayAlt.P.HermitianFormNormLemmas.E.occ_of_ne (genT X) N x.1 x.2.1 x.2.2 (hT x hx)⟩)
    rw [one_mul] at key
    exact key
end Formalism.L2.SG.Pf.MainEqCut
