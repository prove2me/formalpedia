-- Prove2me | solution 1 for GlobalTheory.ShortValueCompare.isDivPt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:18:37.08628+00:00
-- url     : https://prove2.me/submissions/d4a178ed-2ae1-4d2e-8839-cdc9a689e62e

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_9c.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_NormFactorThetaValue
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulMemOfMemSpan
import Definitions.hex_0c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdmissibleFalseIffFirstInvariant
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_06.hex_be.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalNormalisedMulByNatPullbackIso
import Definitions.hex_d3.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ModuliUnivEtaKilled
import Definitions.hex_81.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTranslationSectionsUniversalObject
import Definitions.hex_13.hex_08.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InZhGeoInjStable
import Definitions.hex_83.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsotropicGroupLatticeClassRepresentatives
import Definitions.hex_ca.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPowLeHalfPart
import Theorems.hex_4f.hex_b2.Thm_P2M_GlobalTheory_ShortValueCompare_exists_pow_le_halfPart__14d04803d07a
import Theorems.hex_bd.hex_90.Thm_GlobalTheory_ZhStable_act_natCast
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.ShortValueCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleHarmonicLattice GlobalTheory.IndefiniteRowSideFullHecke.LevelSpanSeparation GlobalTheory.IndefiniteRowSideFullHecke.NormFactorThetaValue GlobalTheory.GenusLatCompare
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
namespace GlobalTheory.ShortValueCompare
theorem _root_.solution {N : ℕ} (hN : N ≠ 0) {T : Over Xo.X} {t : T ⟶ Xo.univ.t.G} (ht : t ^ N = 1)
    (t' : T ⟶ Xo.univ.t.G) : (t' ^ N = t ∧ ∃ j : ℕ, KilledBy Xo (l.Mb ^ j) t') ↔ IsDivPt Xo N t t' := by
  refine and_congr_right fun h => ⟨fun ⟨j, hj⟩ => ?_, fun hk => ?_⟩
  · have h1 : l.Mb ^ j ≤ ann Xo t' := hj
    have h2 : (N : 𝓞 E) * N ∈ ann Xo t' := by
      change t' ≫ _ = 1
      rw [← Nat.cast_mul, ZhStable.act_natCast, MonObj.comp_pow, Category.comp_id, pow_mul, h, ht]
    have h3 : halfPart l N ≤ Ideal.span {(N : 𝓞 E)} ⊔ ann Xo t' :=
      (iInf_le _ j).trans (sup_le_sup_left h1 _)
    change halfPart l N ^ 2 ≤ ann Xo t'
    refine (Ideal.pow_right_mono h3 2).trans ?_
    rw [sq, Ideal.sup_mul, Ideal.mul_sup, Ideal.span_singleton_mul_span_singleton]
    exact sup_le (sup_le ((Ideal.span_singleton_le_iff_mem _).2 h2) Ideal.mul_le_right) Ideal.mul_le_left
  · obtain ⟨k, hk'⟩ := exists_pow_le_halfPart' l.Mb hN
    exact ⟨k * 2, fun a ha => hk a (Ideal.pow_right_mono hk' 2 (pow_mul l.Mb k 2 ▸ ha))⟩
end GlobalTheory.ShortValueCompare
