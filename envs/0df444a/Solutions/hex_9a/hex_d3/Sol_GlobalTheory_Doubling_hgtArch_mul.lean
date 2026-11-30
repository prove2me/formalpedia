-- Prove2me | solution 1 for GlobalTheory.Doubling.hgtArch_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:12:52.29861+00:00
-- url     : https://prove2.me/submissions/2ede9145-b632-4b7f-ad32-4a4fd4a6fb2c

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_5c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAHEqOfMemRatPts
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Theorems.hex_4f.hex_42.Thm_GlobalTheory_Doubling_isCompact_KArch
import Theorems.hex_e7.hex_42.Thm_GlobalTheory_Doubling_continuous_absEw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} (Q : Matrix (Fin (n + n)) (Fin (n + n)) E) (L : Submodule (𝓞 E) (Fin n → E))
variable {σ Q L} {a : GL (Fin n) (AF F ⊗[F] E)}
namespace GlobalTheory.Doubling
theorem _root_.solution (hc : IsCMExt F E σ) {w : InfinitePlace F} {b : GL (Fin n) (w.Completion ⊗[F] E)}
    (p : siegelH w.Completion σ Q) {k : GArch σ Q w} (hk : k ∈ KArch σ Q w b) :
    hgtArch σ Q w b (p * k) = absEw F E w (aH _ σ Q p) := hgtH_mul (continuous_absEw w) (isCompact_KArch hc w b) p hk
end GlobalTheory.Doubling
