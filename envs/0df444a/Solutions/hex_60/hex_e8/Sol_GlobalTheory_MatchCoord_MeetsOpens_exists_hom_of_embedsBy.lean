-- Prove2me | solution 1 for GlobalTheory.MatchCoord.MeetsOpens.exists_hom_of_embedsBy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:07:23.191169+00:00
-- url     : https://prove2.me/submissions/c1ac2687-1885-4e80-8abb-a44754bb946c

import Mathlib
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UnifPreGenericFibreSurjectiveAppTopAndIsIntegral
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_d1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MeetsOpensOfSeparatesSections
import Theorems.hex_1f.hex_b8.Thm_GlobalTheory_MatchCoord_valF_mul
import Theorems.hex_44.hex_bf.Thm_GlobalTheory_MatchCoord_valF_add
import Theorems.hex_b8.hex_a9.Thm_GlobalTheory_MatchCoord_valF_appLE
import Theorems.hex_c1.hex_22.Thm_GlobalTheory_MatchCoord_valF_sec_ne_zero_iff
import Theorems.hex_8e.hex_19.Thm_GlobalTheory_MatchCoord_valF_ratio
import Theorems.hex_3c.hex_e6.Thm_GlobalTheory_MatchCoord_MeetsOpens_exists_hom
import Theorems.hex_da.hex_f9.Thm_GlobalTheory_AmpleSpan_exists_isRatio
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.MatchCoord
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AmpleSpan GlobalTheory.ThetaScalar
variable {F : Type} [Field F] {X X' Y : Scheme.{0}} {J : Type*}
variable {x : J → (Sp F ⟶ X)} {x' : J → (Sp F ⟶ X')}
namespace GlobalTheory.MatchCoord
namespace MeetsOpens
theorem _root_.solution [IsReduced X] [X'.IsSeparated] (hx : MeetsOpens x) {S : Scheme.{0}}
    (f : X ⟶ S) (f' : X' ⟶ S) (hf : ∀ j, x j ≫ f = x' j ≫ f') {H : LB X} {H' : LB X'} {I₁ : Type}
    (t : I₁ → H.Sec) (t' : I₁ → H'.Sec) (hcov : ⨆ i, nonzeroLocus (t i) = ⊤) (he : EmbedsBy f' t')
    (h : ∀ j, ∃ k k', ⊤ ≤ x j ⁻¹ᵁ H.U k ∧ ⊤ ≤ x' j ⁻¹ᵁ H'.U k' ∧ ∃ (c c' : F) (v : I₁ → F), c ≠ 0 ∧ c' ≠ 0 ∧
      ∀ i, valF (x j) _ ((t i).f k) = v i * c ∧ valF (x' j) _ ((t' i).f k') = v i * c') :
    ∃ β : X ⟶ X', ∀ j, x j ≫ β = x' j := by
  choose k k' hk hk' c c' v hc hc' hv using h
  choose haff r' hr' hsurj using he.2
  choose r hr using fun i l => exists_isRatio (t l) (t i)
  have hm : ∀ i j, ⊤ ≤ x j ⁻¹ᵁ nonzeroLocus (t i) → v j i ≠ 0 ∧ ⊤ ≤ x' j ⁻¹ᵁ nonzeroLocus (t' i) := fun i j hj => by
    have e := (valF_sec_ne_zero_iff (t i) (hk j)).2 hj
    rw [(hv j i).1] at e
    refine ⟨left_ne_zero_of_mul e, (valF_sec_ne_zero_iff (t' i) (hk' j)).1 ?_⟩
    rw [(hv j i).2]
    exact mul_ne_zero (left_ne_zero_of_mul e) (hc' j)
  refine hx.exists_hom (fun i => nonzeroLocus (t i)) (fun i => nonzeroLocus (t' i)) hcov haff
    (fun i j hj => (hm i j hj).2) fun i φ => ?_
  obtain ⟨p, rfl⟩ := hsurj i φ
  refine ⟨MvPolynomial.eval₂Hom (f.appLE ⊤ (nonzeroLocus (t i)) le_top).hom (r i) p, fun j hj => ?_⟩
  obtain ⟨hv0, hj'⟩ := hm i j hj
  induction p using MvPolynomial.induction_on with
  | C b =>
    rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
    exact (valF_appLE f ⊤ le_top hj b).trans ((congrArg (valF · ⊤ b) (hf j)).trans (valF_appLE f' ⊤ le_top hj' b).symm)
  | add p q hp hq => rw [map_add, map_add, valF_add hj, valF_add hj', hp, hq]
  | mul_X p l hp =>
    rw [map_mul, map_mul, valF_mul hj, valF_mul hj', hp, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
    congr 1
    have e := valF_ratio (hr i l) hj (hk j)
    have e' := valF_ratio (hr' i l) hj' (hk' j)
    rw [(hv j l).1, (hv j i).1, ← _root_.mul_assoc] at e
    rw [(hv j l).2, (hv j i).2, ← _root_.mul_assoc] at e'
    exact mul_right_cancel₀ hv0 ((mul_right_cancel₀ (hc j) e).symm.trans (mul_right_cancel₀ (hc' j) e'))
end MeetsOpens
end GlobalTheory.MatchCoord
