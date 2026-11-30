-- Prove2me | solution 1 for CoverDenseAlt.Met.exists_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:26:55.80633+00:00
-- url     : https://prove2.me/submissions/9e661cb6-dc04-4254-a594-c974fba553e8

import Definitions.hex_44.hex_02.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalAtLocalRing
import Definitions.hex_74.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeFrameSpecializes
import Definitions.hex_52.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SegreChartBundle
import Definitions.hex_66.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsAtSmul
import Definitions.hex_db.hex_1c.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_FrameBasis
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CoverDenseAlt CoverDenseAlt.Met
open GlobalTheory.CompanionTheory.Ar.RootHt
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {G : Over X} [GrpObj G]
  {Li : Type} [AddCommGroup Li] [Module Ω Li] {r : ℕ}
namespace CoverDenseAlt.Met
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ℂ V] {Λ : Type} [Fintype Λ] (ρ : Λ → ℝ) (hρ : ∀ l, 0 ≤ ρ l)
    (f : Λ → V →ₗ[ℂ] (Fin r → ℂ)) (l₀ : Λ) (h₀ : 0 < ρ l₀) (hf : Function.Injective (f l₀)) :
    ∃ core : InnerProductSpace.Core ℂ V,
      ∀ a b, core.inner a b = ∑ l, (ρ l : ℂ) * ∑ i, starRingEnd ℂ (f l a i) * f l b i := by
  have hre : ∀ a, ∑ l, (ρ l : ℂ) * ∑ i, starRingEnd ℂ (f l a i) * f l a i =
      ((∑ l, ρ l * ∑ i, Complex.normSq (f l a i) : ℝ) : ℂ) := by
    intro a
    push_cast
    simp only [Complex.normSq_eq_conj_mul_self]
  have hnn : ∀ a l, 0 ≤ ρ l * ∑ i, Complex.normSq (f l a i) := fun a l =>
    mul_nonneg (hρ l) (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _)
  refine ⟨{ inner := fun a b => ∑ l, (ρ l : ℂ) * ∑ i, starRingEnd ℂ (f l a i) * f l b i
            conj_inner_symm := fun a b => ?_
            re_inner_nonneg := fun a => ?_
            add_left := fun a b c => ?_
            smul_left := fun a b c => ?_
            definite := fun a ha => ?_ }, fun _ _ => rfl⟩
  · simp only [map_sum, map_mul, Complex.conj_ofReal, Complex.conj_conj, mul_comm]
  · show 0 ≤ (∑ l, (ρ l : ℂ) * ∑ i, starRingEnd ℂ (f l a i) * f l a i).re
    rw [hre, Complex.ofReal_re]
    exact Finset.sum_nonneg fun l _ => hnn a l
  · simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  · simp only [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
  · have h1 : (∑ l, (ρ l : ℂ) * ∑ i, starRingEnd ℂ (f l a i) * f l a i) = 0 := ha
    rw [hre, Complex.ofReal_eq_zero, Finset.sum_eq_zero_iff_of_nonneg fun l _ => hnn a l] at h1
    have h2 := (mul_eq_zero.1 (h1 l₀ (Finset.mem_univ _))).resolve_left h₀.ne'
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg _] at h2
    apply hf
    rw [map_zero]
    funext i
    exact Complex.normSq_eq_zero.1 (h2 i (Finset.mem_univ _))
end CoverDenseAlt.Met
