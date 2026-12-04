-- Prove2me | solution 1 for GlobalTheory.ChartBaseChange.law_bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:12:03.984956+00:00
-- url     : https://prove2.me/submissions/389ea33a-34f8-40d5-83ac-f4ae190b23fd

import Mathlib
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_5c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUniversalJetCoordinatesPullbackStatement
import Definitions.hex_eb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UniversalStatement
import Definitions.hex_b1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartFormalBiext
import Definitions.hex_9c.hex_b3.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_JetTruncNotInjective
import Definitions.hex_0f.hex_30.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBMapPf
import Definitions.hex_a0.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFormalGroupJetsChart
import Theorems.hex_5b.hex_bc.Thm_GlobalTheory_ChartBaseChange_sp_sp
import Theorems.hex_53.hex_4a.Thm_GlobalTheory_ChartBaseChange_subst_sq
import Theorems.hex_3e.hex_13.Thm_GlobalTheory_ChartBaseChange_copy_sq
import Theorems.hex_66.hex_e0.Thm_GlobalTheory_ChartBaseChange_coef_alg
import Theorems.hex_cb.hex_58.Thm_GlobalTheory_ChartBaseChange_pb_ext
import Theorems.hex_ad.hex_d5.Thm_GlobalTheory_ChartBaseChange_left_sq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open GlobalTheory.CharDepth TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ChartBaseChange
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
variable {V V' : Type} [CommRing V] [CommRing V']
variable (φ : V →+* V') (G : Over (Sp V)) [GrpObj G] (G' : Over (Sp V')) [GrpObj G'] (Fm : G'.left ⟶ G.left)
  (hP : IsGrpPullback G' G (spMap φ) Fm)
variable {d : ℕ} (z : GlobalTheory.PowGerm.JetPts G (Fin 1 × Fin d)) (z' : GlobalTheory.PowGerm.JetPts G' (Fin 1 × Fin d))
  (hz : ∀ m, (z' m).left ≫ Fm = spMap (jetCoef φ (Fin 1 × Fin d) m) ≫ (z m).left)
include hP hz
namespace GlobalTheory.ChartBaseChange
theorem _root_.solution (m : ℕ) (F : Fin d → PS V 2 d) (hF : ∀ j, MvPowerSeries.constantCoeff (F j) = 0)
    (F' : Fin d → PS V' 2 d) (hF' : ∀ j, MvPowerSeries.constantCoeff (F' j) = 0)
    (e : ∀ j, F' j = MvPowerSeries.map φ (F j))
    (hl : Formalism.L2.Pj.homAt (𝟙 (Sp V)) (jetSubstP m fun p : Fin 1 × Fin d => psTrunc m (F p.2)) ≫ z m =
      (Formalism.L2.Pj.homAt (𝟙 (Sp V)) (jetCopy d m (0 : Fin 2)) ≫ z m) *
        (Formalism.L2.Pj.homAt (𝟙 (Sp V)) (jetCopy d m (1 : Fin 2)) ≫ z m)) :
    algOverHom (substJ m F' hF') ≫ toAlg (z' m) =
      (algOverHom (jetPt (d := d) (0 : Fin 2) m) ≫ toAlg (z' m)) *
        (algOverHom (jetPt (d := d) (1 : Fin 2) m) ≫ toAlg (z' m)) := by
  apply pb_ext φ G G' Fm hP
  let c : Over.mk ((algOver V' (Jet V' (Fin 2 × Fin d) m)).hom ≫ spMap φ) ⟶
      overAt (𝟙 (Sp V)) (Jet V (Fin 2 × Fin d) m) :=
    Over.homMk (spMap (jetCoef φ (Fin 2 × Fin d) m)) (by
      change spMap _ ≫ spMap (algebraMap V (Jet V (Fin 2 × Fin d) m)) ≫ 𝟙 _ =
        spMap (algebraMap V' (Jet V' (Fin 2 × Fin d) m)) ≫ spMap φ
      rw [Category.comp_id, sp_sp, sp_sp, coef_alg])
  have h := hP.2 (algOver V' (Jet V' (Fin 2 × Fin d) m))
    (algOverHom (jetPt (d := d) (0 : Fin 2) m) ≫ toAlg (z' m))
    (algOverHom (jetPt (d := d) (1 : Fin 2) m) ≫ toAlg (z' m))
    (c ≫ Formalism.L2.Pj.homAt (𝟙 (Sp V)) (jetCopy d m (0 : Fin 2)) ≫ z m)
    (c ≫ Formalism.L2.Pj.homAt (𝟙 (Sp V)) (jetCopy d m (1 : Fin 2)) ≫ z m)
    (left_sq φ G G' Fm z z' hz m _ _ (copy_sq φ 0 m)).symm
    (left_sq φ G G' Fm z z' hz m _ _ (copy_sq φ 1 m)).symm
  refine Eq.trans ?_ h
  rw [← MonObj.comp_mul, ← hl]
  exact left_sq φ G G' Fm z z' hz m _ _ (subst_sq φ 0 m F hF F' hF' e)
end GlobalTheory.ChartBaseChange
