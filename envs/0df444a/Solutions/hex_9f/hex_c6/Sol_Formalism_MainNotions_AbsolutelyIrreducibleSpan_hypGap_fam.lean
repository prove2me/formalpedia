-- Prove2me | solution 1 for Formalism.MainNotions.AbsolutelyIrreducibleSpan.hypGap_fam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:22:56.147127+00:00
-- url     : https://prove2.me/submissions/003f3dac-93ec-4f39-97fb-4c2d2be86181

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_28.hex_b2.Def_Formalism_HarderNarasimhan_StatementPl
import Definitions.hex_e4.hex_9d.Def_Formalism_HermitianLattices_StatementMaj
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Theorems.hex_ca.hex_dd.Thm_Formalism_MainNotions_AbsolutelyIrreducibleSpan_LocV_s_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open Formalism Formalism.MainNotions Formalism.MainNotions.AbsolutelyIrreducibleSpan
open Formalism.BasicNotions
attribute [instance] Lev.nEE Lev.iEE Lev.fEE
open Formalism.BasicNotions.TH (Ix Mat ProvA)
attribute [instance] ThetaTh.aAF ThetaTh.mAF
attribute [instance] LocV.finDat LocV.aPD LocV.mPD LocV.aMS LocV.mMS
namespace Formalism.MainNotions.AbsolutelyIrreducibleSpan
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (x : ℝ) (hx : Fm.x1 < x) (i : Fm.Ix x) {V : Lev (Fm.D x i)}
    {A : AmbForm (Fm.D x i) V.S} (X : LocV (Fm.D x i) V A) : HypGap (Fm.D x i) X := by
  intro τ j h
  have h1 := ((Fm.params x hx i).nodes_gap τ j.1 h).1
  have h2 := (Fm.params x hx i).heightBound_ge_rank_cubic
  have h3 := h2.trans h1
  have hN : ((X.Nst : ℕ) : ℝ) = ((Fm.D x i).R.k : ℝ) + (Fm.D x i).R.m * ((Fm.D x i).R.t + ((Fm.D x i).R.r + 6) + 1) := by
    unfold LocV.Nst
    rw [X.s_eq]
    push_cast
    ring
  rw [← hN] at h3
  have h4 : (((Fm.D x i).R.t : ℝ) + 2 * ((X.Nst : ℕ) : ℝ) ^ 3) <
      ((((Fm.D x i).hc τ).b ⟨j.1 + 1, h⟩ - ((Fm.D x i).hc τ).b ⟨j.1, by omega⟩ : ℚ) : ℝ) := by linarith
  have h5 : ((((Fm.D x i).R.t : ℚ) + 2 * ((X.Nst : ℕ) : ℚ) ^ 3 : ℚ) : ℝ) <
      ((((Fm.D x i).hc τ).b ⟨j.1 + 1, h⟩ - ((Fm.D x i).hc τ).b ⟨j.1, by omega⟩ : ℚ) : ℝ) := by
    push_cast
    push_cast at h4
    exact h4
  exact (Rat.cast_lt (K := ℝ)).1 h5
end Formalism.MainNotions.AbsolutelyIrreducibleSpan
