-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.TensTriFamPf.mraw_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:31:42.141267+00:00
-- url     : https://prove2.me/submissions/3e73eb78-6704-4dbe-a788-23e3565fbc76

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_90.hex_a0.Def_Development_EtaleCohomology_TateTwists_EtaleTensorTripleProductOfFamilyAndLeibniz
import Definitions.hex_e0.hex_f1.Def_Development_EtaleCohomology_TateTwists_EtaleTensorTripleProductFamilyOfGluing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped DirectSum TensorProduct
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TensTriFamPf
variable {R : Type} [CommRing R]
variable {I J K T M L : Cx R}
variable (hg : SecGlue) (τ : Pair I J T) (hτ : τ.IsTensor) (μ' : Pair J K M) (ν' : Pair I M L)
namespace LateralTheory.EtaleFoundations.TensTriFamPf
theorem _root_.solution {V U : Scheme.{0}} (g' : V ⟶ U) {st u w : ℤ} {h2 : st + u = w} (a : Sec (T.X st) U) (c : Sec (K.X u) U) :
    Sec.res g' (mraw hg τ hτ μ' ν' U st u w h2 a c) = mraw hg τ hτ μ' ν' V st u w h2 (Sec.res g' a) (Sec.res g' c) := by
  apply (hg R (L.X w) V).1
  refine loc_mono (hτ.1 V st (Sec.res g' a)) fun W k hW => ?_
  obtain ⟨x, hx⟩ := hW
  rw [← res_comp, res_mraw_eq_of_lift hg τ hτ μ' ν' a c (k ≫ g') x (by rw [hx, res_comp]),
    res_mraw_eq_of_lift hg τ hτ μ' ν' (Sec.res g' a) (Sec.res g' c) k x hx, res_comp]
end LateralTheory.EtaleFoundations.TensTriFamPf
