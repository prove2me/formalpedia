-- Prove2me | solution 2 for GlobalTheory.PlaceInt.ShortTriv.moves_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:44:44.604197+00:00
-- url     : https://prove2.me/submissions/9dad8db2-33fe-4de6-90ef-9bc5588f2072

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_79.hex_0a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_PlaceIdem
import Definitions.hex_70.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ChartValJ
import Definitions.hex_13.hex_08.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InZhGeoInjStable
import Definitions.hex_c1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUniqueNormalisedPullbackRationalNorm
import Definitions.hex_79.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUniqueSymmetricTranslateOddLevel
import Definitions.hex_d0.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymmetricTranslateMulOfCoprimeOrders
import Definitions.hex_34.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_NormalisedPullbackCommutesSymmetricTranslations
import Definitions.hex_d8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymmetricTranslatesMultiplicationPullbackDescrip
import Definitions.hex_81.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueTranslatedProductValuationBoundStatement
import Definitions.hex_87.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsotropicGroupPrimaryDecompositionStatement
import Definitions.hex_19.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_LatticeTrivialAtPrimeIndicesAndUnitsStatement
import Definitions.hex_99.hex_29.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ShortBoundOfTrivAt
import Theorems.hex_dc.hex_af.Thm_GlobalTheory_PlaceInt_ShortTriv_comp_act_natCast
import Theorems.hex_2f.hex_74.Thm_Formalism_FG_InjVAux_Good_pow
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_ad.hex_0b.Thm_GlobalTheory_LatticeIndex_HasMax_pow
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_f5.hex_c7.Thm_GlobalTheory_PlaceInt_moves_of_pulls
import Theorems.hex_77.hex_73.Thm_GlobalTheory_existsUnique_moves


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.ShortTriv
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  (Xo : Moduli Dw l)
variable {S : Type} [CommRing S] {x : Sp S ⟶ Xo.X}
namespace GlobalTheory.PlaceInt.ShortTriv
theorem _root_.solution {N : ℕ} (hN : Odd N) (s : SecN Xo x 1) (F₀ : SecN Xo x (N ^ 2)) (hF : Pulls Xo (N : 𝓞 E) s F₀)
    (a : ptO Xo x ⟶ Xo.univ.t.G) (ha : a ^ N = 1) : Moves Xo a F₀ F₀ := by
  have hN2 : Odd (N ^ 2) := hN.pow
  have h1 := (GlobalTheory.existsUnique_moves E H Dw l Xo S x 1 odd_one 1 (_root_.one_pow 1) s).2
  have hb : a ≫ Xo.univ.t.act.act (N : 𝓞 E) = 1 := by rw [comp_act_natCast Xo a N, ha]
  have hbar : (N : 𝓞 E) * H.bar (N : 𝓞 E) = ((N ^ 2 : ℕ) : 𝓞 E) := by
    rw [map_natCast, Nat.cast_pow, sq]
  exact GlobalTheory.PlaceInt.moves_of_pulls E H Dw l Xo S x (N : 𝓞 E) (N ^ 2) 1 (N ^ 2) hbar (by ring) hN2 1 a hb
    (by rw [_root_.pow_two, _root_.pow_mul, ha, _root_.one_pow]) s s F₀ F₀ h1 hF hF
end GlobalTheory.PlaceInt.ShortTriv
