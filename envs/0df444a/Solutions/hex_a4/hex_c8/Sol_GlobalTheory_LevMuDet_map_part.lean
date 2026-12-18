-- Prove2me | solution 1 for GlobalTheory.LevMuDet.map_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T22:51:28.537488+00:00
-- url     : https://prove2.me/submissions/8c8941ea-52c1-4de2-80a7-d034ea28623c

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiEntryInvariant
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_df.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPowEqSpan
import Definitions.hex_b4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DetIntOfLevel
import Definitions.hex_f9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MuCharacterDetLevelEqLocalTameProduct
import Theorems.hex_c3.hex_30.Thm_GlobalTheory_LevMuDet_loc_eq_locK
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LevMuDet
open GlobalTheory.Mem.Col2 GlobalTheory.Mem.ReadEx GlobalTheory.Mem.LocTriv Formalism.L2.Host
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.LevMuDet
theorem _root_.solution {χ : HChar E} (h : ∀ P, χ.TameAt P) (y : (AfE F E)ˣ) (S : Finset (HeightOneSpectrum (𝓞 E))) (k : S → Eˣ)
    (hk : ∀ P : S, P.1.valuation E (k P : E) = 1)
    (hx : ∀ P : S, Valued.v (evP F P.1 (y : AfE F E) - algebraMap E _ (k P : E)) < 1) :
    χ.1 (part (toIdl F E y) S) = ∏ P : S, χ.locK P.1 (k P) := by
  rw [part, map_prod, ← Finset.prod_coe_sort]
  exact Finset.prod_congr rfl fun P _ => loc_eq_locK (h P.1) (hk P) (hx P)
end GlobalTheory.LevMuDet
