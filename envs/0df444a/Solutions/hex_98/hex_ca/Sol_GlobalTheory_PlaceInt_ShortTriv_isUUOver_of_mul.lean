-- Prove2me | solution 1 for GlobalTheory.PlaceInt.ShortTriv.isUUOver_of_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:23:59.632577+00:00
-- url     : https://prove2.me/submissions/ce339c72-0ad6-4d67-a61e-b69ed1791c0c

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
import Theorems.hex_b0.hex_e0.Thm_GlobalTheory_PlaceInt_moves_mul_of_coprime
import Theorems.hex_2d.hex_af.Thm_GlobalTheory_PlaceInt_uu_through_moves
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
theorem solution {N : ℕ} (hN : Odd N) (s : SecN Xo x 1) (a a' t : ptO Xo x ⟶ Xo.univ.t.G) (ha : a ^ N = 1)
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
