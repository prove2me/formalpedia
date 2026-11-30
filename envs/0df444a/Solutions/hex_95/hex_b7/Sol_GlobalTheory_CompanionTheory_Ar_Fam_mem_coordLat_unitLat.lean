-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fam.mem_coordLat_unitLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:49:16.059109+00:00
-- url     : https://prove2.me/submissions/519d969a-be3f-46c0-8b06-7d10d1276313

import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Theorems.hex_fb.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_Fam_mem_coordLat_iff
import Theorems.hex_07.hex_fd.Thm_GlobalTheory_CompanionTheory_Ar_Fam_chartRing_le_regAt
import Theorems.hex_73.hex_38.Thm_GlobalTheory_CompanionTheory_Ar_Fam_mem_unitLat
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar.Num
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg)
noncomputable section
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
variable {F : Type} [Field F] [Fintype F] {n : ℕ} {Sg : Type} {r s : Sg → ℕ}
variable {X : Scheme.{0}} {ξ : Spec (CommRingCat.of Ω) ⟶ X} {V : Type} [AddCommGroup V] [Module Ω V]
open GlobalTheory.CompanionTheory.Ar.Fam
omit [IsDomain O] [IsDiscreteValuationRing O] [∀ k, Fintype (J k)]
namespace GlobalTheory.CompanionTheory.Ar.Fam
theorem _root_.solution (y : (Σ k, J k) → Ω) (h : CoordTie O ξ (mseg y)) (c : ∀ k, J k) (hc : mseg y c ≠ 0)
    (t : Ω) (a : Fin 1 → Ω) :
    a ∈ coordLat O y (unitLat ξ) (fun _ : Fin 1 => t) c ↔ a 0 * t ∈ chartRing O (mseg y) c := by
  rw [mem_coordLat_iff]
  simp only [Fin.sum_univ_one, smul_eq_mul, mem_unitLat]
  refine ⟨fun H => (h.ring c hc _).2 fun q hq => H q hq fun o => ?_,
    fun H q h1 h2 => chartRing_le_regAt O y c q h1 h2 H⟩
  exact (h.ring c hc _).1 (Subalgebra.algebraMap_mem _ o) q hq
end GlobalTheory.CompanionTheory.Ar.Fam
