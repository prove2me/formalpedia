-- Prove2me | solution 1 for PI.OmLocU.UnN.unitNorm_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:19:24.482181+00:00
-- url     : https://prove2.me/submissions/47994363-a2f2-4de7-82f4-5a3f987b6ef4

import Mathlib
import Definitions.hex_7b.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_SigRAlgebraMap
import Definitions.hex_5c.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_UnitOfPair
import Theorems.hex_5f.hex_63.Thm_PI_OmLocU_UnN_unit_of_pair
import Theorems.hex_6e.hex_b0.Thm_PI_OmLocU_UnN_partner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU PI.OmLocU.UnN
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix Formalism.UG PI.OmLocU.Orb PI.OmLocU
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))
namespace PI.OmLocU.UnN
theorem _root_.solution (hF : FixLoc σ v) (hT : TrNd σ J ψ v) (hP : PrimPerp σ J ψ v Λ) : UnitNorm σ J ψ v Λ := by
  intro hstd hL hsd hun ι _ _ X hX hUX hc
  obtain ⟨π, hπ, p, hp, hpn⟩ := hP hstd hL hsd hun ι X hX hUX hc
  obtain ⟨q, hq, hqp⟩ := partner σ J v Λ hL hsd X hX hUX π p hp hpn
  obtain ⟨t, ht0, htu⟩ := hT hstd hun π hπ _ ((hsd p).1 hp.1 q hq.1) hqp
  obtain ⟨r, hr, u', hu'0, hu'⟩ := unit_of_pair σ J ψ v Λ hF hstd hL hsd X p q hp hq t ht0 htu
  exact ⟨r, hr, u', hu'0, hu'⟩
end PI.OmLocU.UnN
