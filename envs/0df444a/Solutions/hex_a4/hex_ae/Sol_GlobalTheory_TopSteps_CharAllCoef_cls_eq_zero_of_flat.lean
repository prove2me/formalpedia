-- Prove2me | solution 1 for GlobalTheory.TopSteps.CharAllCoef.cls_eq_zero_of_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:08:09.341233+00:00
-- url     : https://prove2.me/submissions/f13ed86c-bdd5-4d9b-9c7e-ae7eac13f0c4

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
import Definitions.hex_91.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocallyConstantTwCoef
import Theorems.hex_3a.hex_58.Thm_GlobalTheory_TopSteps_CharAllCoef_cls_eq_zero
import Theorems.hex_fc.hex_e3.Thm_GlobalTheory_TopSteps_CharAllCoef_zero_mem
import Theorems.hex_ea.hex_3a.Thm_GlobalTheory_LocalIntegers_goodO_integers


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
open ReciprocityTheory.Def (Z1 H1)
open GlobalTheory GlobalTheory.TopSteps GlobalTheory.TopSteps.CharAllCoef
namespace GlobalTheory.TopSteps.CharAllCoef
theorem _root_.solution {l : ℕ} [Fact l.Prime] {P : LocPrime l} (S : TopSit P) {M : Type} [AddCommGroup M]
    [Module S.O M] [Module.Flat S.O M] (W : Representation S.O S.G M) (hL : S.Lem0 W) (hR : S.ResBound W 0)
    (hlc : ∀ (X : Type) [AddCommGroup X] [Module S.O X] [Finite X] (m : M ⊗[S.O] X),
      IsLocallyConstant fun g => twCoef W S.Γ.χ₁ X g m)
    (X : Type) [AddCommGroup X] [Module S.O X] [Finite X] : S.cls W X = {0} := by
  obtain ⟨⟨hD, hV, -⟩, -⟩ := GlobalTheory.LocalIntegers.goodO_integers l S.LL
  have hl : Irreducible S.Γ.lam := S.hyp.1.2.2.2.2.2
  exact @cls_eq_zero S.O S.G _ _ _ hD hV _ hl M _ _ _ W S.Γ.χ₁
    (fun X _ _ => S.cls W X) hlc (fun Y _ _ _ => zero_mem (hL Y).1)
    (fun Y _ _ _ Y' _ _ _ f x => (hL Y).2.2 Y' f x) hR X _ _ _
end GlobalTheory.TopSteps.CharAllCoef
