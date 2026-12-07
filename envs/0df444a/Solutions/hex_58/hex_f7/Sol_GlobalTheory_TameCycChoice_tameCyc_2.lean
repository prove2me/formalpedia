-- Prove2me | solution 2 for GlobalTheory.TameCycChoice.tameCyc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:33:03.889238+00:00
-- url     : https://prove2.me/submissions/64a77693-2629-4d47-b672-9722d9afdd97

import Mathlib
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixedOfPowFixed
import Definitions.hex_d5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemZpowersOfTameGen
import Theorems.hex_08.hex_d6.Thm_GlobalTheory_TameCycChoice_zpow_iff
import Theorems.hex_6a.hex_4d.Thm_GlobalTheory_TameCycChoice_mem_zpowers_of_tameGen
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_28.hex_ad.Thm_GlobalTheory_WildInertiaChar_trivial_on_wild


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.PtCore
open GlobalTheory GlobalTheory.TameCycChoice
namespace GlobalTheory.TameCycChoice
theorem _root_.solution : ∀ (D : D7) (C : NChoice D), NChTie D C → TameCyc D C := by
  intro D C hT i v hv σ hσ
  obtain ⟨ψ₀, -, hW, hK⟩ := hT.psi_eq
  have hl : v ∉ placesOver D.host.E (D.nd.l i) := D.nd.SQ_l i v (Or.inr hv)
  have hmem := mem_zpowers_of_tameGen (D.nd.plOm.1 v) (D.ntw.psiL i) (D.ntw.psiL_open i)
    (fun g hg => GlobalTheory.WildInertiaChar.trivial_on_wild D.host.E D.nd.Om v (D.nd.plOm.1 v) (D.nd.l i)
      (D.nd.lPrime i).out hl (D.nd.plOm.2 v) _ (D.ntw.psiL i) (D.ntw.psiL_open i) (D.ntw.psiL_ord i) g hg)
    (D.nd.restN_tameGenerator_generates i v (Or.inr hv)) σ hσ
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hmem
  refine ⟨m, ?_⟩
  have h0 := (zpow_iff (D.nd.embK i) (algebraMap (D.nd.O i) (FractionRing (D.nd.O i)))
    (IsFractionRing.injective _ _) (ψ₀ (D.nd.w i)) (D.ntw.psiL i) (hK i) σ (D.nd.gam0 i v) m).1 hm.symm
  exact (zpow_iff (C.embW (D.nd.w i))
    ((algebraMap (C.Oe (D.nd.w i)) (FractionRing (C.Oe (D.nd.w i)))).comp
      (algebraMap (D.ntw.Ok (C.twI (D.nd.w i)) (C.k' (D.nd.w i))) (C.Oe (D.nd.w i))))
    ((IsFractionRing.injective (C.Oe (D.nd.w i)) (FractionRing (C.Oe (D.nd.w i)))).comp (C.Oe_inj (D.nd.w i)))
    (ψ₀ (D.nd.w i)) (psiG D C (D.nd.w i)) (hW (D.nd.w i)) σ (D.nd.gam0 i v) m).2 h0
end GlobalTheory.TameCycChoice
