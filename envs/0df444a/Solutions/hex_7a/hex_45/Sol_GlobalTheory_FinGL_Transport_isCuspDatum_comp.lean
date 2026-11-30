-- Prove2me | solution 1 for GlobalTheory.FinGL.Transport.isCuspDatum_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:58:05.405379+00:00
-- url     : https://prove2.me/submissions/c14390b6-06b7-4564-976b-c207febab13d

import Mathlib
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalProductMultiplicity
import Definitions.hex_42.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspProdCharTransport
import Theorems.hex_f4.hex_ad.Thm_GlobalTheory_FinGL_Transport_isIrreducible_comp
import Theorems.hex_54.hex_8b.Thm_GlobalTheory_FinGL_Transport_triMap_surjective
import Theorems.hex_b9.hex_8a.Thm_GlobalTheory_FinGL_Transport_triMap_eq_one_iff
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.Transport
open Formalism.L2.DIV
variable {κ κ' : Type} [Field κ] [Field κ'] {r : ℕ}
namespace GlobalTheory.FinGL.Transport
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ℂ V] (e : κ' ≃+* κ) (b : Fin r → ℕ)
    (σ : Representation ℂ (blockTri (κ := κ) b) V) (h : IsCuspDatum b σ) :
    IsCuspDatum b (σ.comp (triMap (e : κ' →+* κ) b) : Representation ℂ (blockTri (κ := κ') b) V) where
  mono := h.mono
  irr := isIrreducible_comp σ _ (triMap_surjective e b) h.irr
  infl := fun p hp => h.infl _ fun i j hij => (triMap_eq_one_iff _ b p i j).2 (hp i j hij)
  cusp := fun S hS y hy => h.cusp S hS y fun u hu => by
    obtain ⟨u', rfl⟩ := triMap_surjective e b u
    exact hy u' fun i j hij => hu i j fun h' => hij ((triMap_eq_one_iff _ b u' i j).1 h')
end GlobalTheory.FinGL.Transport
