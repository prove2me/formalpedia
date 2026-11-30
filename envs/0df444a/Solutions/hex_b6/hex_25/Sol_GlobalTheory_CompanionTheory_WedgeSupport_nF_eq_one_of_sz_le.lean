-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WedgeSupport.nF_eq_one_of_sz_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:13:47.447523+00:00
-- url     : https://prove2.me/submissions/6f070444-466b-47aa-9085-e242f88bf90f

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_72.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSupportOfSize
import Theorems.hex_0a.hex_15.Thm_P2M_GlobalTheory_CompanionTheory_WedgeSupport_nF_nonneg__d785ac93ad22
import Theorems.hex_e1.hex_e1.Thm_P2M_GlobalTheory_CompanionTheory_WedgeSupport_sz_nonneg__e970719c3510
import Theorems.hex_d6.hex_14.Thm_GlobalTheory_CompanionTheory_WedgeSupport_one_le_sz_pow_mul_nF
import Theorems.hex_9c.hex_e7.Thm_GlobalTheory_CompanionTheory_WedgeSupport_nF_le_sz_pow
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1 NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WedgeSupport
namespace GlobalTheory.CompanionTheory.WedgeSupport
theorem _root_.solution (hF : MulF) {K ι κ : Type} [NormedField K] [IsUltrametricDist K] [Fintype ι] [Fintype κ]
    [DecidableEq κ] {A : Matrix ι κ K} {Y : Matrix κ ι K} (h : Y * A = 1) (hY : sz Y ≤ 1) (hA : sz A ≤ 1) :
    nF A = 1 := by
  apply le_antisymm
  · exact (nF_le_sz_pow hF A).trans (pow_le_one₀ (sz_nonneg' A) hA)
  · have h1 := one_le_sz_pow_mul_nF hF h
    have h2 : sz Y ^ Fintype.card κ ≤ 1 := pow_le_one₀ (sz_nonneg' Y) hY
    nlinarith [nF_nonneg' A]
end GlobalTheory.CompanionTheory.WedgeSupport
