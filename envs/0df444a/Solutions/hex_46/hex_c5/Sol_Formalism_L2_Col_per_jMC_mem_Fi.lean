-- Prove2me | solution 1 for Formalism.L2.Col.per_jMC_mem_Fi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T18:41:35.03488+00:00
-- url     : https://prove2.me/submissions/563c856e-3679-44c7-ad43-73f47480fb2a

import Definitions.hex_8c.hex_ea.Def_Formalism_LocalToGlobal_Columns_TiedValFi
import Definitions.hex_b3.hex_4e.Def_Formalism_LocalToGlobal_Columns_RecordInst
import Definitions.hex_ca.hex_6d.Def_Formalism_LocalToGlobal_Columns_TiedPer
import Theorems.hex_8e.hex_f8.Thm_Formalism_L2_Col_GSD_Dua_jOf_mem_Fi
import Theorems.hex_62.hex_a2.Thm_Formalism_L2_Col_ptEv_gram_unit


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) {SG' : Finset (HeightOneSpectrum (𝓞 X.E))}
  (ΛM : LevFam X.E X.K (R.N R.m - 1) SG')
variable (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x)) (hM : (rowGSD W ΛM).Ok)
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (z : Fin ((rowGSD W ΛM).hDim hM) → ℂ) :
    jMCL W ΛM σ₀ hσ hM z ∈ (ptEv W ΛM σ₀ hσ).Fi :=
  (perDua W ΛM).jOf_mem_Fi (ptEv W ΛM σ₀ hσ) (ptOk W ΛM hX) (ptEv_gram_unit W ΛM σ₀ hσ) ((rowGSD W ΛM).hB hM) z
end Formalism.L2.Col
