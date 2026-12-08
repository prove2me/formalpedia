-- Prove2me | solution 1 for Formalism.L2.Col.lowCC_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T02:20:59.220418+00:00
-- url     : https://prove2.me/submissions/26178399-728a-4d6d-8dce-84ef736bc168

import Definitions.hex_d8.hex_ff.Def_Formalism_LocalToGlobal_Columns_RecChainCUnfPol
import Definitions.hex_ec.hex_f9.Def_Formalism_LocalToGlobal_Columns_StabMapRLInjective
import Theorems.hex_17.hex_c8.Thm_Formalism_L2_Col_lowCL_ev
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : LevCh X Pr R) (bm : Λ.β R.m)
  {SG' : Finset (HeightOneSpectrum (𝓞 X.E))} (hSG : Pr.vGs ⊆ SG')
  (ΛM : LevFam X.E X.K (R.N R.m - 1) SG')
variable {W Λ bm ΛM}
namespace Formalism.L2.Col
theorem _root_.solution (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x)) (u : Pr.Word)
    (x : VV X.K (W.lamTrue u R.m)) :
    lowCC W Λ bm ΛM σ₀ hσ u (evV X.emb 1 (W.lamTrue u R.m) σ₀ x) = (ptEv W ΛM σ₀ hσ).ev (brC W u x) :=
  lowCL_ev σ₀ hσ u x
end Formalism.L2.Col
