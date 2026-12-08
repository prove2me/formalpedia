-- Prove2me | solution 1 for Formalism.L2.Col.ctl_lamJsym_lamJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T17:07:07.140137+00:00
-- url     : https://prove2.me/submissions/4ba39c52-7a35-4a06-98a8-9a69419c5da3

import Definitions.hex_77.hex_01.Def_Formalism_LocalToGlobal_Columns_ChainTopLaw
import Definitions.hex_b6.hex_9f.Def_Formalism_LocalToGlobal_Columns_ReferenceKernelEquivOfLastComponent
import Definitions.hex_b1.hex_66.Def_Formalism_LocalToGlobal_Columns_ChainTopLawB
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl
import Theorems.hex_c1.hex_cb.Thm_Formalism_L2_Col_lamJsym_eq_lamSym


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {K : Type} [Field K] (σ₀ : K →+* ℂ) (ψ₀ : AddChar (𝓞 E ⧸ P.asIdeal) K)
    (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) {n k₀ rS t j : ℕ} (ht : 0 < t) (hn : k₀ + 2 * rS + 1 + j * t ≤ n) (h : k₀ + 2 * rS + 1 ≤ n)
    (M : ↥(HJsym (𝓞 E ⧸ P.asIdeal) n k₀ (k₀ + 2 * rS + 1) t j rS h)) :
    letI := resField P
    σ₀ ((lamJsym ψ₀ χ n k₀ (k₀ + 2 * rS + 1) t j rS h M : Kˣ) : K) =
      Formalism.L2.Forms.lamJ (glmPsi (RingEquiv.refl (𝓞 E ⧸ P.asIdeal)) σ₀ ψ₀) (fun s => glmChi (RingEquiv.refl (𝓞 E ⧸ P.asIdeal)) σ₀ (χ s))
        (k₀ + 2 * rS + 1) t j k₀ ((M.1 : Matrix (Fin n) (Fin n) (𝓞 E ⧸ P.asIdeal)).map (RingEquiv.refl (𝓞 E ⧸ P.asIdeal))) := by
  letI := resField P
  rw [lamJsym_eq_lamSym (RingEquiv.refl (𝓞 E ⧸ P.asIdeal)) σ₀ ψ₀ χ ht hn h M]
  rfl
end Formalism.L2.Col
