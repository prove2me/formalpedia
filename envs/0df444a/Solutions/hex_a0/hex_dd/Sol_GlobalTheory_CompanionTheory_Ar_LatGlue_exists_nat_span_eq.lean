-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LatGlue.exists_nat_span_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:38:42.21029+00:00
-- url     : https://prove2.me/submissions/12538af0-646c-4509-837a-587c29c9e7b0

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_98.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkSpecializes
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_a5.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeGlueOverPrimes
import Theorems.hex_cd.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_LatGlue_mem_regAt_of_mul
import Theorems.hex_d0.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_LatGlue_exists_matrix
import Theorems.hex_a8.hex_71.Thm_GlobalTheory_CompanionTheory_Ar_LatGlue_span_le_of_coeff
import Theorems.hex_a9.hex_34.Thm_GlobalTheory_CompanionTheory_Ar_LatGlue_exists_nat_mul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LatGlue
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.LatGlue
theorem _root_.solution [CharZero Ω] (hξ : IsCptGen ξ) (W : X.Opens) (hW : IsAffineOpen W) {r : ℕ}
    (b c : Fin r → E) (hb : LinearIndependent Ω b) (hc : LinearIndependent Ω c)
    (hs : Submodule.span Ω (Set.range b) = Submodule.span Ω (Set.range c))
    (h : ∀ q : Cpt ξ, q.1 ∈ W → (∀ n : ℕ, n.Prime → ¬ InFibre ξ n q) →
      Submodule.span (regAt ξ q) (Set.range b) = Submodule.span (regAt ξ q) (Set.range c)) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ q : Cpt ξ, q.1 ∈ W → (∀ n : ℕ, n.Prime → n ∣ m → ¬ InFibre ξ n q) →
      Submodule.span (regAt ξ q) (Set.range b) = Submodule.span (regAt ξ q) (Set.range c) := by
  obtain ⟨A, hA, hA'⟩ := exists_matrix b c hc hs.le
  obtain ⟨B, hB, hB'⟩ := exists_matrix c b hb hs.ge
  have h1 : ∀ i j, ∃ m : ℕ, m ≠ 0 ∧ ∀ q : Cpt ξ, q.1 ∈ W → (m : Ω) * A i j ∈ regAt ξ q := fun i j =>
    exists_nat_mul_mem hξ W hW _ fun q hq hch =>
      hA' (regAt ξ q) (fun i => (h q hq hch) ▸ Submodule.subset_span ⟨i, rfl⟩) i j
  have h2 : ∀ i j, ∃ m : ℕ, m ≠ 0 ∧ ∀ q : Cpt ξ, q.1 ∈ W → (m : Ω) * B i j ∈ regAt ξ q := fun i j =>
    exists_nat_mul_mem hξ W hW _ fun q hq hch =>
      hB' (regAt ξ q) (fun i => (h q hq hch).symm ▸ Submodule.subset_span ⟨i, rfl⟩) i j
  choose m1 hm1 hr1 using h1
  choose m2 hm2 hr2 using h2
  have hm : (∏ i, ∏ j, (m1 i j * m2 i j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ =>
      mul_ne_zero (hm1 i j) (hm2 i j)
  have hd : ∀ i j, m1 i j * m2 i j ∣ ∏ i, ∏ j, (m1 i j * m2 i j) := fun i j =>
    (Finset.dvd_prod_of_mem (fun j => m1 i j * m2 i j) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j, (m1 i j * m2 i j)) (Finset.mem_univ i))
  refine ⟨_, hm, fun q hq hu => le_antisymm ?_ ?_⟩
  · exact span_le_of_coeff _ b c A hA fun i j =>
      mem_regAt_of_mul q hm ((dvd_mul_right _ _).trans (hd i j)) hu (hr1 i j q hq)
  · exact span_le_of_coeff _ c b B hB fun i j =>
      mem_regAt_of_mul q hm ((dvd_mul_left _ _).trans (hd i j)) hu (hr2 i j q hq)
end GlobalTheory.CompanionTheory.Ar.LatGlue
