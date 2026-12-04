-- Prove2me | solution 1 for GlobalTheory.ShortValueCompare.splitsZ_iff_of_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:29:09.396889+00:00
-- url     : https://prove2.me/submissions/90cd13f7-cbee-4c62-8e0d-74f4ab0c2154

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
import Theorems.hex_6f.hex_26.Thm_GlobalTheory_ShortValueCompare_inZh_iff
import Theorems.hex_f1.hex_49.Thm_GlobalTheory_ShortValueCompare_exists_enum
import Theorems.hex_3d.hex_ac.Thm_GlobalTheory_ShortValueCompare_inZ_comp
import Theorems.hex_14.hex_26.Thm_GlobalTheory_ShortValueCompare_splitsZ_iff
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
theorem _root_.solution {n N : ℕ} {Λ : Lat E n} (hs : Λ.SelfDual) (h : Λ.Admissible l.M N) {S : Type}
    [CommRing S] (x0 : Sp S ⟶ Xo.X)
    (z : Fin ((toGen Λ).zCard N (Dw.p + Dw.q)) → Fin n → (ptO Xo x0 ⟶ Xo.univ.t.G)) :
    SplitsZ Xo h x0 z ↔ (∀ i, InZh Xo (toGen Λ) N (z i)) ∧ GeoInj Xo x0 z := by
  rw [splitsZ_iff]
  refine and_congr_right fun hz => and_iff_left_of_imp fun hg k _ _ ψ a ha => ?_
  obtain ⟨e, -, he⟩ := exists_enum Xo (spMap ψ ≫ x0) hs h
  choose τ hτ using fun i => (he _).1 (inZ_comp Xo h (ptRes Xo x0 ψ) ((inZh_iff Xo h _).1 (hz i)))
  have hi : Function.Injective τ := fun i j hij => hg k ψ (ptRes Xo x0 ψ) rfl
    ((hτ i).symm.trans ((congrArg e hij).trans (hτ j)))
  obtain ⟨j, rfl⟩ := (he a).1 ((inZh_iff Xo h a).1 ha)
  obtain ⟨i, rfl⟩ := Finite.surjective_of_injective hi j
  exact ⟨i, (hτ i).symm⟩
end GlobalTheory.ShortValueCompare
