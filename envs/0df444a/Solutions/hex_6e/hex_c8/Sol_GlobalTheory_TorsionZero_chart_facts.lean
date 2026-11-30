-- Prove2me | solution 1 for GlobalTheory.TorsionZero.chart_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:48:19.265744+00:00
-- url     : https://prove2.me/submissions/6181212f-5e92-4cca-ab3e-0af7df262001

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_0b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniquePointOfRingHom
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_NonemptyGradedAlgebraSubGrading
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_CardZerosOnTorsionCosetLe
import Theorems.hex_7c.hex_2e.Thm_GlobalTheory_TorsionZero_chart_algebra
import Theorems.hex_3c.hex_be.Thm_GlobalTheory_TorsionZero_res_constFn
import Theorems.hex_c0.hex_93.Thm_GlobalTheory_TorsionZero_gr_eq_gs
import Theorems.hex_36.hex_91.Thm_GlobalTheory_TorsionZero_gr_res
import Theorems.hex_33.hex_e4.Thm_GlobalTheory_TorsionZero_exists_ratio
import Theorems.hex_fd.hex_8b.Thm_GlobalTheory_TorsionZero_gr_injective
import Theorems.hex_cc.hex_84.Thm_GlobalTheory_TorsionZero_exists_chart_pow
import Theorems.hex_11.hex_0b.Thm_GlobalTheory_TorsionZero_eq_of_gr_eq
import Theorems.hex_64.hex_aa.Thm_GlobalTheory_LBGerm_gs_pow
import Theorems.hex_ad.hex_f8.Thm_GlobalTheory_exists_chart_of_mem_nonzeroLocus
import Theorems.hex_63.hex_97.Thm_GlobalTheory_mem_nonzeroLocus_iff_isUnit
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Complex Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators Real
open GlobalTheory GlobalTheory.TorsionZero
variable {K : Type} [Field K] {X : Scheme.{0}} (p : X ⟶ Sp K) {L : LB X}
  {R : Type} [CommRing R] [Algebra K R] {𝒜 : ℕ → Submodule K R}
  (Φ : ∀ e : ℕ, (lbPow L e).Sec ≃ 𝒜 e)
  (ρ : ∀ j : PUnit → L.ι, R →+* Γ(X, (lbPow L 0).U j))
namespace GlobalTheory.TorsionZero
theorem _root_.solution [IsIntegral X] [SetLike.GradedMonoid 𝒜] (hL : L.IsLB)
    (hρc : ∀ j a, ρ j (algebraMap K R a) = constFn p _ a)
    (hρ : ∀ j e (s : (lbPow L e).Sec), ρ j (Φ e s) = s.f j) {N : ℕ} {σ : Type}
    (s : σ → (lbPow L N).Sec) (i : σ) (hi : genericPoint X ∈ Out.nonzeroLocus (s i))
    [Algebra K Γ(X, Out.nonzeroLocus (s i))]
    (halg : ∀ a, algebraMap K Γ(X, Out.nonzeroLocus (s i)) a = constFn p _ a)
    (r : σ → Γ(X, Out.nonzeroLocus (s i)))
    (hr : ∀ j k, resG X (inf_le_right : Out.nonzeroLocus (s i) ⊓ (lbPow L N).U k ≤ _) ((s j).f k) =
      resG X inf_le_left (r j) * resG X inf_le_right ((s i).f k))
    (hgen : Function.Surjective (MvPolynomial.aeval r : MvPolynomial σ K →ₐ[K] _)) :
    r i = 1 ∧ (∀ n (G : MvPolynomial σ K), G.IsHomogeneous n →
        (MvPolynomial.aeval (fun j => (Φ N (s j) : R)) G = 0 ↔ MvPolynomial.aeval r G = 0)) ∧
      ∀ e, ∀ y ∈ 𝒜 (N * e), ∃ (n : ℕ) (G : MvPolynomial σ K), G.IsHomogeneous (n + e) ∧
        y * (Φ N (s i) : R) ^ n = MvPolynomial.aeval (fun j => (Φ N (s j) : R)) G := by
  obtain ⟨k, hk⟩ := exists_chart_pow hL (genericPoint X)
  letI : Algebra K (X.presheaf.stalk (genericPoint X)) :=
    ((gr _ ⊤ trivial).comp (constHom p ⊤)).toAlgebra
  have hc : ∀ (U : X.Opens) (hU : genericPoint X ∈ U) a, gr _ U hU (constFn p U a) =
      algebraMap K (X.presheaf.stalk (genericPoint X)) a := fun U hU a =>
    (congrArg (gr _ U hU) (res_constFn p le_top a).symm).trans (gr_res _ le_top hU trivial _)
  let θ : R →ₐ[K] X.presheaf.stalk (genericPoint X) :=
    { (gr _ _ hk).comp (ρ k) with
      commutes' := fun a => (congrArg (gr _ _ hk) (hρc k a)).trans (hc _ hk a) }
  let l : Γ(X, Out.nonzeroLocus (s i)) →ₐ[K] X.presheaf.stalk (genericPoint X) :=
    { gr _ _ hi with commutes' := fun a => (congrArg (gr _ _ hi) (halg a)).trans (hc _ hi a) }
  have hθ : ∀ e (t : (lbPow L e).Sec), θ (Φ e t) = gr _ _ hk (t.f k) := fun e t =>
    congrArg (gr _ _ hk) (hρ k e t)
  refine chart_algebra 𝒜 (fun j => (Φ N (s j)).2) θ l r i (eq_of_gr_eq Φ ρ hρ k hk)
    (gr_injective _ _ hi) hgen (fun j => ?_) ?_ fun e y hy => ?_
  · have hW : genericPoint X ∈ Out.nonzeroLocus (s i) ⊓ (lbPow L N).U k := ⟨hi, hk⟩
    have h1 := congrArg (gr _ _ hW) (hr j k)
    rw [map_mul] at h1
    rw [hθ, hθ]
    exact (gr_res _ _ hW hk _).symm.trans (h1.trans
      (congrArg₂ (· * ·) (gr_res _ _ hW hi _) (gr_res _ _ hW hk _)))
  · rw [hθ]
    have h1 := (mem_nonzeroLocus_iff_isUnit (s i) (k := k) hk).1 hi
    exact ((gr_eq_gs _ _ hk _).symm ▸ h1 : IsUnit (gr _ _ hk ((s i).f k))).ne_zero
  · obtain ⟨u, hu⟩ := (Φ (N * e)).surjective ⟨y, hy⟩
    obtain rfl : (Φ (N * e) u : R) = y := congrArg Subtype.val hu
    have hm : (Φ N (s i) : R) ^ e ∈ 𝒜 (N * e) := by
      have := SetLike.pow_mem_graded e (Φ N (s i)).2
      rwa [smul_eq_mul, mul_comm] at this
    obtain ⟨t, ht⟩ := (Φ (N * e)).surjective ⟨_, hm⟩
    have ht' : (Φ (N * e) t : R) = (Φ N (s i) : R) ^ e := congrArg Subtype.val ht
    have htf : ∀ j, t.f j = (show Γ(X, (lbPow L (N * e)).U j) from (s i).f j) ^ e := fun j => by
      refine (hρ j _ t).symm.trans ?_
      rw [ht', map_pow]
      exact congrArg (· ^ e) (hρ j N (s i))
    obtain ⟨f, hf⟩ := exists_ratio u t (Out.nonzeroLocus (s i)) fun y hy => by
      obtain ⟨j, hj⟩ := exists_chart_of_mem_nonzeroLocus hy
      have h1 := (mem_nonzeroLocus_iff_isUnit (s i) hj).1 hy
      refine (mem_nonzeroLocus_iff_isUnit t (k := j) hj).2 ?_
      have h2 := (congrArg (gs (𝟙 X) y _) (htf j)).trans (LBGerm.gs_pow (𝟙 X) y _ hj _ e)
      exact h2.symm ▸ h1.pow e
    refine ⟨f, ?_⟩
    rw [← map_pow, ← ht', hθ, hθ]
    exact hf k _ hi hk
end GlobalTheory.TorsionZero
