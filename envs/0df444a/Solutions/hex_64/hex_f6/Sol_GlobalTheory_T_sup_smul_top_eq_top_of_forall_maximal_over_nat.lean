-- Prove2me | solution 1 for GlobalTheory.T.sup_smul_top_eq_top_of_forall_maximal_over_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T00:34:22.125502+00:00
-- url     : https://prove2.me/submissions/73f9789b-c83e-4c8d-94d6-8b86b3b0f5f2

import Mathlib
import Definitions.hex_38.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupSmulTopEqTopOfForallMaximalOverNat
import Mathlib
import Definitions.hex_59.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHostUnitAddConjEqOne
import Definitions.hex_51.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupSmulTopEqTopOfForallMaximalOverNatStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_ed.hex_f5.Thm_GlobalTheory_sup_smul_top_eq_top_of_maximal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LowDat GlobalTheory.LowFilt
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] {X : Type} [AddCommGroup X] [Module (𝓞 E) X]
    (N : Submodule (𝓞 E) X) (n : ℕ) (hn : 0 < n)
    (h : ∀ 𝔮 : Ideal (𝓞 E), 𝔮.IsMaximal → (n : 𝓞 E) ∈ 𝔮 → N ⊔ 𝔮 • (⊤ : Submodule (𝓞 E) X) = ⊤),
    N ⊔ Ideal.span {(n : 𝓞 E)} • (⊤ : Submodule (𝓞 E) X) = ⊤ := by
  first | exact @GlobalTheory.sup_smul_top_eq_top_of_maximal | exact GlobalTheory.sup_smul_top_eq_top_of_maximal | (intros; apply GlobalTheory.sup_smul_top_eq_top_of_maximal <;> assumption)
end _root_.GlobalTheory.T
