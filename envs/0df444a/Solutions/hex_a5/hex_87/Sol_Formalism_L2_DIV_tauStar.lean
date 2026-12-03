-- Prove2me | solution 1 for Formalism.L2.DIV.tauStar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:29:01.754234+00:00
-- url     : https://prove2.me/submissions/36164110-5467-451f-9f18-3d3fb3757b13

import Definitions.hex_fa.hex_ad.Def_Formalism_LocalToGlobal_Divisibility_ConjugationAtDistinguishedPlace
import Definitions.hex_a2.hex_20.Def_Formalism_LocalToGlobal_UnitaryNorms_PowValCast
import Definitions.hex_99.hex_af.Def_Formalism_LocalToGlobal_Divisibility_CoeffLemmas
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_83.hex_e0.Thm_Formalism_L2_DIV_CoF_val_star
import Theorems.hex_25.hex_c7.Thm_Formalism_L2_DIV_val_tauCo


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.L2.Host Formalism.DivisionValues
namespace Formalism.L2.DIV
theorem _root_.solution : TauStar := by
  intro ι L LL _ h hL s x y hy
  apply CoF.val_injective ι LL
  rw [CoF.val_star, val_tauCo, val_tauCo]
  apply ι.injective
  rw [conjQb_spec]
  have h1 := hL x.2 (ι.comp (s.liftNormal Qb).toRingHom)
  have h2 : ∀ u : L, s.liftNormal Qb (u : Qb) = s u := fun u => AlgHom.liftNormal_commutes s Qb u
  have h3 : ι (s.liftNormal Qb (conjQb ι x)) = starRingEnd ℂ (ι (s.liftNormal Qb (x : Qb))) := h1
  rw [← hy, h2, h2] at h3
  exact h3.symm
end Formalism.L2.DIV
