-- Prove2me | solution 1 for Formalism.L2.SG.Pf.stepClassG_of_pair_unram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:20:23.306591+00:00
-- url     : https://prove2.me/submissions/8d50ef8c-0868-4cea-a57f-6b09a6391c73

import Mathlib
import Definitions.hex_03.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqSteps
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_8a.hex_95.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldMemLevelOfCoprime
import Definitions.hex_39.hex_63.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqClass
import Theorems.hex_7c.hex_ea.Thm_Formalism_L2_SG_Pf_MainEqClass_gval_ne
import Theorems.hex_98.hex_be.Thm_Formalism_L2_SG_Pf_MainEqClass_lam_eq
import Theorems.hex_94.hex_02.Thm_P2M_Formalism_L2_SG_Pf_MainEqClass_lam__eq_fc13a35669da
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_21.hex_77.Thm_Formalism_L2_SG_Closed_BetaFree_holds
import Theorems.hex_31.hex_93.Thm_Formalism_L2_SG_Closed_ScalarEquiv_holds
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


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
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.Pf.MainEqCut
  Formalism.L2.SG.Pf.MainEqSteps
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.L2.SG.Pf.MainEqClass
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hP : PairOfRowC) (hU : GUnramC) : StepClassG := by
  intro D X Y u h3 hT
  have hBF := Formalism.L2.SG.Closed.BetaFree_holds D u u (fun i => ⟨h3 i, hU D i⟩)
  refine ⟨fun t ht => ?_, fun t ht t' ht' hr h1 h2 => ?_,
    fun t ht t' ht' t'' ht'' hr1 hr2 h1 h2 h3 h4 => ?_⟩
  ·
    have hΛ := (Y.rowsOK u).1 t.lam t.mem
    have hg := gval_ne Y u t ht
    obtain ⟨β, hp, hs, hsc⟩ := (Formalism.L2.SG.Closed.ScalarEquiv_holds D u u (X.Fu u) t.lam hΛ).refl ⟨carr Y u t, hg⟩
    have hp0 := hP D X Y u hT t t ht ht rfl
    obtain ⟨e1, e2⟩ := hBF (X.Fu u) t.lam hΛ (carr Y u t) (carr Y u t) hg hg β _ hp hp0
    show s0T t t = 1 ∧ scalT t t
    unfold s0T scalT
    rw [if_pos ⟨rfl, rfl⟩]
    refine ⟨?_, ⟨rfl, rfl⟩, ?_, ?_⟩
    · exact e1.symm.trans hs
    · exact e1.symm.trans hs
    · exact e2.1 hsc
  ·
    have hl := lam_eq Y u hr
    have hl' := lam'_eq Y u hr
    have hΛ := (Y.rowsOK u).1 t.lam t.mem
    have hg := gval_ne Y u t ht
    have hg' := gval_ne Y u t' ht'
    obtain ⟨-, hs, hsc⟩ := (show scalT t t' from h2)
    have hPD' : TermDef.PD D t.lam (lf D (X.Fu u)) u t'.frame := hl ▸ t'.rep.2.2.2.2
    set y : TermDef.Carrier (TermDef.PD D t.lam (lf D (X.Fu u)) u) := ⟨t'.frame, hPD'⟩
    have a : Formalism.L2.SG.Corank.ScalRelD D u (X.Fu u) t.lam ⟨carr Y u t, hg⟩ ⟨y, hg'⟩ :=
      ⟨_, hP D X Y u hT t t' ht ht' hr, hs, hsc⟩
    obtain ⟨β, hp, hs2, hsc2⟩ := (Formalism.L2.SG.Closed.ScalarEquiv_holds D u u (X.Fu u) t.lam hΛ).symm a
    have hp0 := hP D X Y u hT t' t ht' ht hr.symm
    rw [← hl] at hp0
    obtain ⟨e1, e2⟩ := hBF (X.Fu u) t.lam hΛ y (carr Y u t) hg' hg β _ hp hp0
    show s0T t' t = 1 ∧ scalT t' t
    unfold s0T scalT
    rw [if_pos ⟨hl.symm, hl'.symm⟩, ← hl]
    refine ⟨?_, ⟨rfl, hl'.symm⟩, ?_, ?_⟩
    · exact e1.symm.trans hs2
    · exact e1.symm.trans hs2
    · exact e2.1 hsc2
  ·
    have hl := lam_eq Y u hr1
    have hl2 := lam_eq Y u hr2
    have hl' := lam'_eq Y u hr1
    have hl2' := lam'_eq Y u hr2
    have hΛ := (Y.rowsOK u).1 t.lam t.mem
    have hg := gval_ne Y u t ht
    have hg' := gval_ne Y u t' ht'
    have hg'' := gval_ne Y u t'' ht''
    obtain ⟨-, hs1, hsc1⟩ := (show scalT t t' from h2)
    obtain ⟨-, hs2, hsc2⟩ := (show scalT t' t'' from h4)
    have hPD' : TermDef.PD D t.lam (lf D (X.Fu u)) u t'.frame := hl ▸ t'.rep.2.2.2.2
    have hPD'' : TermDef.PD D t.lam (lf D (X.Fu u)) u t''.frame := (hl.trans hl2) ▸ t''.rep.2.2.2.2
    set y : TermDef.Carrier (TermDef.PD D t.lam (lf D (X.Fu u)) u) := ⟨t'.frame, hPD'⟩
    set z : TermDef.Carrier (TermDef.PD D t.lam (lf D (X.Fu u)) u) := ⟨t''.frame, hPD''⟩
    have a : Formalism.L2.SG.Corank.ScalRelD D u (X.Fu u) t.lam ⟨carr Y u t, hg⟩ ⟨y, hg'⟩ :=
      ⟨_, hP D X Y u hT t t' ht ht' hr1, hs1, hsc1⟩
    have hp2 := hP D X Y u hT t' t'' ht' ht'' hr2
    rw [← hl] at hp2 hs2 hsc2
    have b : Formalism.L2.SG.Corank.ScalRelD D u (X.Fu u) t.lam ⟨y, hg'⟩ ⟨z, hg''⟩ := ⟨_, hp2, hs2, hsc2⟩
    obtain ⟨β, hp, hs3, hsc3⟩ := (Formalism.L2.SG.Closed.ScalarEquiv_holds D u u (X.Fu u) t.lam hΛ).trans a b
    have hp0 := hP D X Y u hT t t'' ht ht'' (hr1.trans hr2)
    obtain ⟨e1, e2⟩ := hBF (X.Fu u) t.lam hΛ (carr Y u t) z hg hg'' β _ hp hp0
    show s0T t t'' = 1 ∧ scalT t t''
    unfold s0T scalT
    rw [if_pos ⟨hl.trans hl2, hl'.trans hl2'⟩]
    refine ⟨?_, ⟨hl.trans hl2, hl'.trans hl2'⟩, ?_, ?_⟩
    · exact e1.symm.trans hs3
    · exact e1.symm.trans hs3
    · exact e2.1 hsc3
end Formalism.L2.SG.Pf
