-- Prove2me | solution 1 for LateralTheory.KummerTheory.AW.sec_map_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:18:35.902809+00:00
-- url     : https://prove2.me/submissions/07f27558-77c2-4622-bf18-29fdfc100427

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.AW
variable {R : Type} [CommRing R]
variable {E : Spc} {I : Cx R} {n : ℤ}
namespace LateralTheory.KummerTheory.AW
theorem _root_.solution {F G : Shv R} {ι : Type*} (s : Finset ι) (φ : ι → (F ⟶ G)) {U : Scheme.{0}} (x : Sec F U) :
    Sec.map (∑ i ∈ s, φ i) x = ∑ i ∈ s, Sec.map (φ i) x :=
  map_sum (AddMonoidHom.mk' (fun φ : F ⟶ G => Sec.map φ x) (fun _ _ => rfl)) φ s
end LateralTheory.KummerTheory.AW
