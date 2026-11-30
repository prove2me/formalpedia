-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.flt_twist_monomial_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:39:27.006552+00:00
-- url     : https://prove2.me/submissions/1e19fb9e-d7b3-47e7-8189-f771362a04c4

import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Theorems.hex_6b.hex_dd.Thm_Formalism_MainNotions_G_GLWeightTheory_flt_hom_monomial
import Theorems.hex_3d.hex_9f.Thm_Formalism_MainNotions_G_GLWeightTheory_flt_twistX_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {R : Type*} [CommRing R] {ι : Type*} {n : ℕ} (LL : Letters ι) (S : Set ι) (j : Fin n)
    {e : ℤ} {bm : Bool} (h : flt_compat e bm) (al : ι × Fin n →₀ ℕ) :
    twistSub LL S j (monomial al (1 : R)) ∈ (laurentCoeffFiltration R n (ι × Fin n) e).F (-flt_cost LL S bm al) := by
  have h1 := flt_hom_monomial _ (twistSub (R := R) LL S j) (-flt_cost LL S bm) (flt_twistX_mem LL S j h) al
  rwa [AddMonoidHom.neg_apply] at h1
end Formalism.MainNotions.G.GLWeightTheory
