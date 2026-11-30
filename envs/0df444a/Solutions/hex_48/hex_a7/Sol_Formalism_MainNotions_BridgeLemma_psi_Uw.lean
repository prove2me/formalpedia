-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.psi_Uw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:15:06.565503+00:00
-- url     : https://prove2.me/submissions/f70a6a35-c3db-4f60-a2c5-dcdf5fd32f65

import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
open Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} (A : ∀ p : HeightOneSpectrum (𝓞 F), LocAt F E sig p) (δ : ∀ p, (A p).Fp)
variable {A δ}
variable (H : DiffHyp A δ)
include H
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (p : HeightOneSpectrum (𝓞 F)) (w u : (A p).Ep) (hu : u ∈ Uw A δ p w) : (A p).psiE (w * u) = 1 := by
  have h1 : w * u * algebraMap _ _ (δ p) ∈ (A p).O := by
    have := hu.2
    have e : w * u * algebraMap _ _ (δ p) = w * algebraMap _ _ (δ p) * u := by ring
    rw [e]; exact this
  have := (H.dual p (w * u)).2 h1 1 (A p).O.one_mem
  rwa [mul_one] at this
end Formalism.MainNotions.BridgeLemma
