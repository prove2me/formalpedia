-- Prove2me | solution 1 for Formalism.L2.Col.clPf_lamGBS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:03:38.260799+00:00
-- url     : https://prove2.me/submissions/a096414e-eb11-4e34-a102-ad3b59964702

import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiA
import Definitions.hex_5d.hex_8d.Def_Formalism_LocalToGlobal_Columns_OcbTIntOfStab
import Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
import Definitions.hex_e2.hex_ce.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiPf
import Theorems.hex_bc.hex_ee.Thm_Formalism_L2_Col_clPf_lamGvS
import Theorems.hex_0a.hex_52.Thm_Formalism_L2_Col_frameEntry_integral_of_stabilizer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hq0 : (q : E) ≠ 0) (ψ₀ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) {k₀ r t J n c : ℕ}
    (hk : k₀ ≤ n) (hkr : k₀ < r) (hJ : r + J * t ≤ n + c) {γ : Sp E (n + c) ≃ₗ[E] Sp E (n + c)}
    (hγ : γ ∈ stabL E (n + c) (LocE.lamY P q n c fun i => i + 1)) :
    LocE.lamGBS q ψ₀ χ k₀ r t J n c γ.toLinearMap = clPfLam ψ₀ χ k₀ r t J (clPfRed P q k₀ c n c n γ.toLinearMap) := by
  unfold LocE.lamGBS
  exact clPf_lamGvS ψ₀ χ hkr _ (fun p p' hp hp' => frameEntry_integral_of_stabilizer hq0 hk (by omega) (by omega) hγ)
end Formalism.L2.Col
