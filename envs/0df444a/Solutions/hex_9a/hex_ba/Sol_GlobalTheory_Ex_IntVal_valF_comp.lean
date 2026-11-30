-- Prove2me | solution 1 for GlobalTheory.Ex.IntVal.valF_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:58:06.33242+00:00
-- url     : https://prove2.me/submissions/73c82d45-6eed-4db5-bd32-14e7eb9cfafb

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_65.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBimultiplicativeOfSecondQuotConst
import Definitions.hex_f9.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationValuesIntOfAdmissibleBase
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_Ex_IntVal_evR_comp
import Theorems.hex_c4.hex_d3.Thm_GlobalTheory_Ex_IntVal_valF_eq
import Theorems.hex_68.hex_52.Thm_GlobalTheory_Ex_IntVal_le_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.IntVal
namespace GlobalTheory.Ex.IntVal
theorem _root_.solution {S F : Type} [CommRing S] [Field F] (f : S →+* F) {Y : Scheme.{0}} (r : Sp S ⟶ Y) (U : Y.Opens)
    (h : ⊤ ≤ r ⁻¹ᵁ U) (a : Γ(Y, U)) : valF (spMap f ≫ r) U a = f (evR r U h a) := by
  rw [valF_eq _ _ (le_comp f r U h), evR_comp f r U h]
end GlobalTheory.Ex.IntVal
