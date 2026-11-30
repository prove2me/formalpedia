-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_powerSum_finite_f16eb407319a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:03:15.628753+00:00
-- url     : https://prove2.me/submissions/f3f76ccf-9640-42b9-ad76-a13cb808fc19

import Mathlib
import Definitions.hex_ff.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_GenericPointSectionHypotheses
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_e9.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreJoin
import Definitions.hex_21.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisLast
import Definitions.hex_6c.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_FiniteTwistsDegreeFormOfFirst
import Theorems.hex_f6.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_aeval_CX_of_isHomogeneous_a76b4fe1a18c
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver GeneratesOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution {K : Type} [Fintype K] {ι : K → Type} (y : (Σ k, ι k) → Ω) (γ β : K → ℤ) {r : ℕ}
    (η : Fin (r + 1) → Ω) (H : ℕ → Submodule S Ω) (hH : ∀ b : ℕ, H b = secOver S y (γ + b • β))
    {n : ℕ} (deg : Fin n → ℕ) (gen : Fin n → Ω) (hgen : ∀ k, gen k ∈ H (deg k))
    (hle : ∀ b : ℕ, H b ≤ Submodule.span S {z | ∃ (k : Fin n) (f : MvPolynomial (Fin (r + 1)) S) (e : ℕ),
        f.IsHomogeneous e ∧ e + deg k = b ∧ z = aeval η f * gen k}) :
    Module.Finite (IndefiniteRowSideFullHecke.Kleiman2.genRing S η) (IndefiniteRowSideFullHecke.Kleiman2.powerSum S y γ β η) := by
  set Q := Submodule.span (IndefiniteRowSideFullHecke.Kleiman2.genRing S η)
    (Set.range fun k => Polynomial.C (gen k) * Polynomial.X ^ deg k) with hQ
  have hmem : ∀ (b : ℕ) (s : Ω), s ∈ H b → Polynomial.C s * Polynomial.X ^ b ∈ Q := by
    intro b s hs
    have key : ∀ t ∈ Submodule.span S {z | ∃ (k : Fin n) (f : MvPolynomial (Fin (r + 1)) S) (e : ℕ),
        f.IsHomogeneous e ∧ e + deg k = b ∧ z = aeval η f * gen k}, Polynomial.C t * Polynomial.X ^ b ∈ Q := by
      intro t ht
      induction ht using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨k, f, e, hf, he, rfl⟩ := hz
        have hg : aeval (fun j => Polynomial.C (η j) * Polynomial.X) f ∈ IndefiniteRowSideFullHecke.Kleiman2.genRing S η := by
          rw [IndefiniteRowSideFullHecke.Kleiman2.genRing, Algebra.adjoin_range_eq_range_aeval]
          exact ⟨f, rfl⟩
        have h1 : Polynomial.C (aeval η f * gen k) * Polynomial.X ^ b =
            (⟨_, hg⟩ : IndefiniteRowSideFullHecke.Kleiman2.genRing S η) • (Polynomial.C (gen k) * Polynomial.X ^ deg k) := by
          rw [Subalgebra.smul_def, smul_eq_mul]
          change _ = aeval (fun j => Polynomial.C (η j) * Polynomial.X) f * _
          rw [aeval_CX_of_isHomogeneous η hf, ← he, pow_add, map_mul]
          ring
        rw [h1]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      | zero => simp
      | add a c _ _ ha hc =>
        rw [map_add, add_mul]
        exact add_mem ha hc
      | smul a z _ hz =>
        have h1 : Polynomial.C (a • z) * Polynomial.X ^ b =
            (⟨algebraMap S (Polynomial Ω) a, Subalgebra.algebraMap_mem _ a⟩ : IndefiniteRowSideFullHecke.Kleiman2.genRing S η) •
              (Polynomial.C z * Polynomial.X ^ b) := by
          rw [Subalgebra.smul_def, smul_eq_mul]
          change _ = algebraMap S (Polynomial Ω) a * _
          rw [Polynomial.algebraMap_apply, Algebra.smul_def, map_mul]
          ring
        rw [h1]
        exact Submodule.smul_mem _ _ hz
    exact key s (hle b hs)
  have heq : IndefiniteRowSideFullHecke.Kleiman2.powerSum S y γ β η = Q := by
    apply le_antisymm
    · rw [IndefiniteRowSideFullHecke.Kleiman2.powerSum, Submodule.span_le]
      rintro _ ⟨b, s, hs, rfl⟩
      exact hmem b s (by rw [hH b]; exact hs)
    · rw [hQ, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨deg k, gen k, by rw [← hH (deg k)]; exact hgen k, rfl⟩
  rw [Module.Finite.iff_fg, heq]
  exact Submodule.fg_span (Set.finite_range _)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
