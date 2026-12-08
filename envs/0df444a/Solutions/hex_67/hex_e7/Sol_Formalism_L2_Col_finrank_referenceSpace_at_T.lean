-- Prove2me | solution 1 for Formalism.L2.Col.finrank_referenceSpace_at_T
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T00:56:57.416634+00:00
-- url     : https://prove2.me/submissions/637d2e38-4ede-4df0-af10-984144ba4252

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
import Theorems.hex_03.hex_16.Thm_Formalism_L2_Col_finrank_stepFi
import Theorems.hex_fd.hex_ed.Thm_Formalism_L2_Col_duStarC_eq
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ac.hex_cc.Thm_Formalism_L2_Col_finrank_MfV_eq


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
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R} {Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs}
variable {σ₀ : X.K →+* ℂ}
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hf : X.f = R.f) (σ₀ : X.K →+* ℂ)
    (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x)) (u : Pr.Word) (G : ChainGlob W σ₀) (A : ChainArg W Λ G u) (Ps : CharT X Pr)
    (hPs : Ps.Ok) (hfree : (stepGSD W Λ u 0).Free) (N : AtTNum) (Ch : Chars X Pr R.m) (hΛ : Λ 0 = colLev Ch 0)
    (hbig : 2 * X.f * R.k < Pr.g 0 - 1) :
    (Module.finrank ℂ (recAtT hX hPr hf σ₀ hσ u G A Ps hPs hfree N).Mu0 : ℝ) =
      ((recAtT hX hPr hf σ₀ hσ u G A Ps hPs hfree N).duStar : ℝ) *
        (((recAtT hX hPr hf σ₀ hσ u G A Ps hPs hfree N).T : ℝ) ^ R.k - 1) ^ X.f := by
  show (Module.finrank ℂ (stepEv W Λ σ₀ hσ u 0).Fi : ℝ) = (duStarC W Λ u : ℝ) * ((Pr.T u : ℝ) ^ R.k - 1) ^ X.f
  rw [finrank_stepFi hX σ₀ hσ u 0, duStarC_eq Ch hΛ hX hPr hbig u]
  have key : ∀ Λ' : LevFam X.E X.K (R.N 0) Pr.vGs, Λ' = colLev Ch 0 →
      Module.finrank X.K (formGSD (colVal W u 0 (Pr.vT u) Pr.vGs) Λ').EqFun = Module.finrank X.K (MfV W Ch u) := by
    rintro _ rfl
    rfl
  rw [show Module.finrank X.K (stepGSD W Λ u 0).EqFun = Module.finrank X.K (MfV W Ch u) from key (Λ 0) hΛ]
  exact finrank_MfV_eq W Ch hX hPr hbig u
end Formalism.L2.Col
