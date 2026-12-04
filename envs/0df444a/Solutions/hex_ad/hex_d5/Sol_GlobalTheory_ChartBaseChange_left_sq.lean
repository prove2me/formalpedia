-- Prove2me | solution 1 for GlobalTheory.ChartBaseChange.left_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T12:55:02.166911+00:00
-- url     : https://prove2.me/submissions/3c0c5fc6-2842-4b73-9e51-4e42a2ad68f1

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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
include hz
namespace GlobalTheory.ChartBaseChange
theorem _root_.solution {n : ℕ} (m : ℕ) (g : Jet V (Fin 1 × Fin d) m →ₐ[V] Jet V (Fin n × Fin d) m)
    (g' : Jet V' (Fin 1 × Fin d) m →ₐ[V'] Jet V' (Fin n × Fin d) m)
    (h : (g' : Jet V' (Fin 1 × Fin d) m →+* Jet V' (Fin n × Fin d) m).comp (jetCoef φ _ m) =
      (jetCoef φ _ m).comp (g : Jet V (Fin 1 × Fin d) m →+* Jet V (Fin n × Fin d) m)) :
    (algOverHom g' ≫ toAlg (z' m)).left ≫ Fm =
      spMap (jetCoef φ (Fin n × Fin d) m) ≫ (Formalism.L2.Pj.homAt (𝟙 (Sp V)) g ≫ z m).left := by
  change (spMap (g' : Jet V' (Fin 1 × Fin d) m →+* Jet V' (Fin n × Fin d) m) ≫ (z' m).left) ≫ Fm =
    spMap _ ≫ spMap (g : Jet V (Fin 1 × Fin d) m →+* Jet V (Fin n × Fin d) m) ≫ (z m).left
  rw [Category.assoc, hz, ← Category.assoc, sp_sp, h, ← sp_sp, Category.assoc]
end GlobalTheory.ChartBaseChange
