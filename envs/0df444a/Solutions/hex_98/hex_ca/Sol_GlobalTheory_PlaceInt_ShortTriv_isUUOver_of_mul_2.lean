-- Prove2me | solution 2 for GlobalTheory.PlaceInt.ShortTriv.isUUOver_of_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:11:42.707276+00:00
-- url     : https://prove2.me/submissions/a869ccae-4bf8-4f60-b53f-ae1642b6efbe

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
import Theorems.hex_60.hex_27.Thm_GlobalTheory_PlaceInt_ShortTriv_moves_self
import Theorems.hex_2f.hex_74.Thm_Formalism_FG_InjVAux_Good_pow
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_AmpleSpan_IsRatio_unique
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_ArcTransport_GtRel_unique
import Theorems.hex_5d.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_unique
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_48.hex_11.Thm_GlobalTheory_ConstFam_IsFETranslate_unique
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_95.hex_82.Thm_GlobalTheory_IsRatioFamily_unique
import Theorems.hex_ad.hex_0b.Thm_GlobalTheory_LatticeIndex_HasMax_pow
import Theorems.hex_21.hex_0e.Thm_GlobalTheory_LatticeIndex_HasMax_unique
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_b0.hex_e0.Thm_GlobalTheory_PlaceInt_moves_mul_of_coprime
import Theorems.hex_2d.hex_af.Thm_GlobalTheory_PlaceInt_uu_through_moves
import Theorems.hex_0a.hex_f3.Thm_GlobalTheory_SecGlue_Can_unique
import Theorems.hex_13.hex_a5.Thm_GlobalTheory_SecRingIso_Corresp_unique
import Theorems.hex_74.hex_bd.Thm_GlobalTheory_SecRingIso_FnCorresp_unique
import Theorems.hex_9e.hex_c5.Thm_GlobalTheory_TorusUnit_IsCharNear_unique
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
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
theorem _root_.solution {N : ℕ} (hN : Odd N) (s : SecN Xo x 1) (a a' t : ptO Xo x ⟶ Xo.univ.t.G) (ha : a ^ N = 1)
    (ha' : a' ^ (N ^ 2) = 1) (ht : t ^ (N ^ 2) = 1) {m m' : ℕ} (hc : Nat.Coprime m' m) (ham : a ^ m = 1)
    (ham' : a' ^ m' = 1) (F : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L ((N : ℤ) ^ 2) (ptO Xo x)))
    (hF : IsUUOver Xo.univ.t.G Xo.univ.t.PP N s (a * a') t F) : IsUUOver Xo.univ.t.G Xo.univ.t.PP N s a' t F := by
  have hN2 : Odd (N ^ 2) := hN.pow
  have haN2 : a ^ (N ^ 2) = 1 := by rw [_root_.pow_two, _root_.pow_mul, ha, _root_.one_pow]
  have hprod : (a * a') ^ (N ^ 2) = 1 := by rw [_root_.mul_pow, haN2, ha', _root_.one_mul]
  have huu := (GlobalTheory.PlaceInt.uu_through_moves E H Dw l Xo S x N hN s).1
  obtain ⟨F₀, F₁, hP, hM, hT⟩ := (huu (a * a') t F hprod ht).1 hF
  obtain ⟨⟨G₁, hG₁, -⟩, -⟩ := GlobalTheory.existsUnique_moves E H Dw l Xo S x (N ^ 2) hN2 a' ha' F₀
  have hfix : Moves Xo a F₀ F₀ := moves_self Xo hN s F₀ hP a ha
  have hG : Moves Xo (a' * a) F₀ G₁ :=
    (GlobalTheory.PlaceInt.moves_mul_of_coprime E H Dw l Xo S x (N ^ 2) hN2 a' a m' m ha' haN2 hc ham' ham F₀ F₀ G₁ hfix).1 hG₁
  rw [_root_.mul_comm a' a] at hG
  have hEq : G₁ = F₁ :=
    (GlobalTheory.existsUnique_moves E H Dw l Xo S x (N ^ 2) hN2 (a * a') hprod F₀).1.unique hG hM
  subst hEq
  exact (huu a' t F ha' ht).2 ⟨F₀, G₁, hP, hG₁, hT⟩
end GlobalTheory.PlaceInt.ShortTriv
