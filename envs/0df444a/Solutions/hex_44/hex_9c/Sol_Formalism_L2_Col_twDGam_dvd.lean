-- Prove2me | solution 1 for Formalism.L2.Col.twDGam_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T00:19:57.827077+00:00
-- url     : https://prove2.me/submissions/f13a0879-4652-4d84-a72d-e4f68a583be3

import Mathlib
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalRingCardinality_DataForms
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_24.hex_d0.Def_Formalism_LocalToGlobal_Columns_AdjointFrobeniusPreservesRamified
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_c5.hex_03.Def_Formalism_LocalToGlobal_Columns_InputsLemmas
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_6a.hex_e2.Def_Formalism_LocalToGlobal_Columns_DGamAut
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_78.hex_93.Def_Formalism_LocalToGlobal_Columns_Record
import Theorems.hex_16.hex_28.Thm_Formalism_L2_Col_famLcm_dvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms
variable {X : Fields} {Pr : Primes X} {R : Ranks}
attribute [instance] ChainGlob.ιFin
variable {W : Wts X Pr.Word R} {σ₀ : X.K →+* ℂ}
namespace Formalism.L2.Col
theorem _root_.solution (G : ChainGlob W σ₀) (a : G.ι) (u : Pr.Word) (j : ℕ) (hj : j ≤ R.m)
    (c : (chF W G.sel (G.mu a) (G.L a) u j).Cl) :
    Nat.card (FamStab (chF W G.sel (G.mu a) (G.L a) u j) c) ∣ twDGam G := by
  unfold twDGam
  refine (famLcm_dvd _ (G.twOk a u j) c).trans ?_
  refine dvd_trans ?_ (Finset.dvd_lcm (Finset.mem_univ a))
  refine dvd_trans ?_ (Finset.dvd_lcm (Finset.mem_univ u))
  exact Finset.dvd_lcm (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
end Formalism.L2.Col
