-- Prove2me | solution 1 for GlobalTheory.ShortValueCompare.thVal_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:40:46.401391+00:00
-- url     : https://prove2.me/submissions/9873f8b8-079c-45a1-9da5-d6cd6e59eac9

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
import Theorems.hex_aa.hex_2a.Thm_GlobalTheory_ShortValueCompare_selfDual_of_inGenus
import Theorems.hex_a5.hex_ad.Thm_GlobalTheory_ShortValueCompare_shortValAt_iff_locVal
import Theorems.hex_15.hex_6c.Thm_GlobalTheory_GenusLatCompare_harmL_eq
import Theorems.hex_48.hex_60.Thm_GlobalTheory_GenusLatCompare_levOK_iff
import Theorems.hex_45.hex_c2.Thm_GlobalTheory_GenusLatCompare_trivAt_iff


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
theorem _root_.solution (nab : NabV Xo c) {S : Type} [CommRing S] [Algebra c.F S] (y : FrPt Xo c S) {n : ℕ}
    (Λ : Lat E n) (N : ℕ) (β : c.F) (w : (Fin n → LevQ Dw l) → c.F) (a : (E →+* ℂ) × ℕ → ℕ)
    (P : MvPolynomial (LtN Dw n) c.F) (v : S) :
    ThVal Xo c nab y Λ N β (normCoef c w) a P v ↔
      (Λ.InGenus ∧ (toGen Λ).TrivAt l.M ∧ β ≠ 0 ∧ P ∈ harmL (Dw := Dw) c (toGen Λ) a) ∧ (toGen Λ).LevOK N l.M ∧
        ShortValAt Xo c nab w (toGen Λ) β N P y v := by
  rw [trivAt_iff, harmL_eq, levOK_iff]
  exact and_congr_right fun hr =>
    ⟨fun ⟨h, hv⟩ => ⟨h, (shortValAt_iff_locVal Xo c nab y (selfDual_of_inGenus hr.1) h β w P v).2 hv⟩,
      fun ⟨h, hv⟩ => ⟨h, (shortValAt_iff_locVal Xo c nab y (selfDual_of_inGenus hr.1) h β w P v).1 hv⟩⟩
end GlobalTheory.ShortValueCompare
