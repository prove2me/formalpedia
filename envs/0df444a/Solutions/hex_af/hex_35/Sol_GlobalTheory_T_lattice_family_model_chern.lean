-- Prove2me | solution 1 for GlobalTheory.T.lattice_family_model_chern
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:25:02.016151+00:00
-- url     : https://prove2.me/submissions/187c3166-4b3e-4183-a18a-d6b35b4b1eaf

import Mathlib
import Definitions.hex_20.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyModelChern
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_6f.hex_11.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyModelChernStatement
import Theorems.hex_7c.hex_65.Thm_GlobalTheory_CompanionTheory_Ar_FamLines_main
import Theorems.hex_73.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_FlattenLines_main
import Theorems.hex_9a.hex_24.Thm_GlobalTheory_CompanionTheory_Ar_Num_ChartNoethFrac_main
import Theorems.hex_0b.hex_cd.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamConstr_main
import Theorems.hex_67.hex_46.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeGoodBaseChange_main
import Theorems.hex_6a.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeProj_main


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (Ω : Type) [Field Ω] [Algebra O Ω] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (x : (Σ k, ι k) → Ω) (d : ℕ), GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.IsModelOver O (mcIdeal O x) d → fnField O x = ⊤ → ∀ {F : Type} [Zero F] [One F] [Fintype F] {n : ℕ} {Sg : Type} [Fintype Sg] {r s : Sg → ℕ} (p : ℕ), p.Prime → ∀ (w : O) (χ : Sg → F → O) (φ : Equiv.Perm Sg) (D : (∀ k, ι k) → LieLatticeData Ω F n Sg r s), IsLatticeFamily O x p w χ φ D → (∀ c, mseg x c ≠ 0 → (D c).Good₁ (chartRing O (mseg x) c) p (fun τ a => algebraMap O Ω (χ τ a))) → ∃ (K' : Type) (_ : Fintype K') (_ : DecidableEq K') (ι' : K' → Type) (_ : ∀ k, Fintype (ι' k)) (z : (Σ k, ι' k) → Ω), GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.IsModelOver O (mcIdeal O (joinCoord x z)) d ∧ (∀ τ i, ∃ (u : Ω) (a : _ → ℤ), u ≠ 0 ∧ IsLine O (joinCoord x z) u a fun c => (pullFamily O x z D c).xId (fun a => algebraMap O Ω (χ τ a)) i) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.FamLines.main | exact GlobalTheory.CompanionTheory.Ar.FamLines.main | (intros; apply GlobalTheory.CompanionTheory.Ar.FamLines.main <;> assumption)
end _root_.GlobalTheory.T
