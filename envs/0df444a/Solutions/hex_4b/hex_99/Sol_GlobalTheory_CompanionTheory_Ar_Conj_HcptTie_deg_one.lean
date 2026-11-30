-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Conj.HcptTie.deg_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:06:20.841817+00:00
-- url     : https://prove2.me/submissions/3c1ea69c-f51a-48db-b75d-b30afb988d4b

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ed.hex_d5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CurveSemiAbelianConjecture
import Definitions.hex_81.hex_15.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_SeparableFormGroupElementFixesUniquePositiveLine
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_1a.hex_14.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FibrePowerFreePullbackStatement
import Definitions.hex_6c.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PowFnsOfAbelianGenericStatement
import Definitions.hex_db.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtNoetherianModelNoetherianStatement
import Definitions.hex_89.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeTensorPowerLineBundleStatement
import Definitions.hex_b8.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EtaleSpaceCohomologyEqZeroOfSimplicialRowExact
import Definitions.hex_8d.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGenericStatement
import Definitions.hex_26.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FinrankFiniteFlatTorsionSubschemeEqCardPoints
import Definitions.hex_5f.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootLinesUnramifiedPrimes
import Theorems.hex_24.hex_d4.Thm_GlobalTheory_CompanionTheory_Ar_Conj_HcptTie_exists_gen
import Theorems.hex_9c.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_Conj_HcptTie_tens_gen
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Conj.HcptTie
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {V : Type} [AddCommGroup V]
  [Module Ω V]
variable {K : Type} [Fintype K] {ι : K → Type} {y : (Σ k, ι k) → Ω}
namespace GlobalTheory.CompanionTheory.Ar.Conj.HcptTie
theorem _root_.solution {G G' : Lat ξ Ω} {T : Set (Cpt ξ)} {a : K → ℤ} {e : Ω} (hG : G.IsVBOn Set.univ 1 ⊤)
    (hd : (Lat.tens (fun _ : Unit => G) fun _ => (1 : ℤ)).IsDegOn Set.univ y a e) (h : ∀ q ∈ T, G' q = G q) :
    G'.IsDegOn T y a e := by
  refine ⟨hd.1, fun q hq c hc => ?_⟩
  obtain ⟨s, hs⟩ := exists_gen hG (Set.mem_univ q)
  have ht := tens_gen hG 1 (Set.mem_univ q) hs
  rw [h q hq, hs.2, ← hd.2 q (Set.mem_univ q) c hc, ht.2, zpow_one]
end GlobalTheory.CompanionTheory.Ar.Conj.HcptTie
