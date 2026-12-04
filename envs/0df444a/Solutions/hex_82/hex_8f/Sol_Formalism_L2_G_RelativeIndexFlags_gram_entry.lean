-- Prove2me | solution 1 for Formalism.L2.G.RelativeIndexFlags.gram_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:17:11.499062+00:00
-- url     : https://prove2.me/submissions/658f1568-7c66-4233-a621-071a02b64e86

import Definitions.hex_81.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_LatSOfLocBasis
import Definitions.hex_1e.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOne
import Definitions.hex_f7.hex_e0.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_GramInvIntV
import Theorems.hex_43.hex_28.Thm_Formalism_UG_P_hform_mulVec
import Theorems.hex_28.hex_28.Thm_Formalism_UG_P_hform_single


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG Formalism.L2.G.Cmp
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable (v : HeightOneSpectrum (𝓞 F))
  (φ : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F)
  (halg : ∀ a : v.adicCompletion F, φ ((1 : E) ⊗ₜ[F] a) = (a, a))
variable (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E)
namespace Formalism.L2.G.RelativeIndexFlags
theorem _root_.solution (B' : GL (Fin n) E) (a b : Fin n) :
    (cT (σ : E →+* E) (B' : Matrix (Fin n) (Fin n) E) * J * (B' : Matrix (Fin n) (Fin n) E)) a b =
      hform (σ : E →+* E) J ((B' : Matrix (Fin n) (Fin n) E) *ᵥ Pi.single a 1) ((B' : Matrix (Fin n) (Fin n) E) *ᵥ Pi.single b 1) := by
  rw [Formalism.UG.P.hform_mulVec, Formalism.UG.P.hform_single]
end Formalism.L2.G.RelativeIndexFlags
