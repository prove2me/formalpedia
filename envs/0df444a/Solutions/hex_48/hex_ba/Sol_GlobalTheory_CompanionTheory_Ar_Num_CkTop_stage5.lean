-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.CkTop.stage5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T05:21:43.723173+00:00
-- url     : https://prove2.me/submissions/1b12d42a-51d7-40d1-a27d-df36e2156017

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_ee.hex_53.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartRingsNoetherianFractionStatement
import Definitions.hex_95.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModelOverPrimePermModuleLatticeStatement
import Definitions.hex_72.hex_08.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyModelFactsStatement
import Definitions.hex_29.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyModelComparisonStatement
import Definitions.hex_6f.hex_11.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyModelChernStatement
import Definitions.hex_b7.hex_04.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyInjectiveModelStatement
import Definitions.hex_22.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFactsOfNormalHoldsStatement
import Definitions.hex_35.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeAnnihilatorLatticeHoldsStatement
import Definitions.hex_ed.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModelRefinementExistsStatement
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModelOverModPLatticeEigenSplitStatement
import Definitions.hex_0c.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DescentRelationsFromModels
import Theorems.hex_82.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_Num_CkTop_inj_of_model
import Theorems.hex_3c.hex_a8.Thm_GlobalTheory_CompanionTheory_Ar_Num_CkTop_charData_of
import Theorems.hex_8a.hex_ad.Thm_GlobalTheory_T_chart_rings_noetherian_fraction
import Theorems.hex_e0.hex_aa.Thm_GlobalTheory_T_lattice_facts_of_normal_holds
import Theorems.hex_9a.hex_44.Thm_GlobalTheory_T_model_over_mod_p_lattice_eigen_split
import Theorems.hex_d1.hex_72.Thm_PositivityTheory_Xgn_A_s_blowupfibre_hfam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.CkTop
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {x : (Σ k, ι k) → Ω} {d : ℕ}
  {F : Type} [Zero F] [One F] [Fintype F] {n : ℕ} {Sg : Type} [Fintype Sg] {r s : Sg → ℕ}
  {p : ℕ} {w : O} {χ : Sg → F → O} {φ : Equiv.Perm Sg} {D : (∀ k, ι k) → LieLatticeData Ω F n Sg r s}
namespace GlobalTheory.CompanionTheory.Ar.Num.CkTop
theorem _root_.solution (hmod : GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.IsModelOver O (mcIdeal O x) d) (hfn : fnField O x = ⊤) (hp : p.Prime) (hfam : IsLatticeFamily O x p w χ φ D) (hN : NormalCharts O x) (h1 : (∀ c, mseg x c ≠ 0 → (D c).Good₁ (chartRing O (mseg x) c) p (fun τ a => algebraMap O Ω (χ τ a)))) (h2 : (∀ c, mseg x c ≠ 0 → (D c).Good₂ (chartRing O (mseg x) c) p (fun τ a => algebraMap O Ω (χ τ a))))
    (hl : (∀ τ i, ∃ (u : Ω) (a : _ → ℤ), u ≠ 0 ∧ IsLine O x u a fun c => (D c).xId (fun a => algebraMap O Ω (χ τ a)) i)) : ∀ (Lie W : ∀ τ, ChartBundle O (mseg x) (r τ) (Fin (r τ) → Ω)) (Om OmHT : ∀ τ, ChartBundle O (mseg x) (s τ) (Fin (s τ) → Ω)), HasBundles O x D Lie W Om OmHT → CkRelations O x d p φ Lie W Om OmHT :=
  GlobalTheory.T.model_over_mod_p_lattice_eigen_split O Ω K ι x d hmod p hp w χ φ D hfam h1 h2
    (fun c hc => GlobalTheory.T.lattice_facts_of_normal_holds (D c) (chartRing O (mseg x) c) p _ _
      (charData_of (inj_of_model hmod) hp hfam c) (hfam.base c hc) hp
      ((GlobalTheory.T.chart_rings_noetherian_fraction O Ω K ι x).1 c) ((GlobalTheory.T.chart_rings_noetherian_fraction O Ω K ι x).2.1 hfn c hc) (hN c hc) φ
      (hfam.test c hc) (h1 c hc) (h2 c hc)) hl
end GlobalTheory.CompanionTheory.Ar.Num.CkTop
