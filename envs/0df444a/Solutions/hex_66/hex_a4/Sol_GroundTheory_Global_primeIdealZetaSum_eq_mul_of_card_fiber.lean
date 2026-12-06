-- Prove2me | solution 1 for GroundTheory.Global.primeIdealZetaSum_eq_mul_of_card_fiber
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:23:32.166277+00:00
-- url     : https://prove2.me/submissions/cb337130-372f-409b-8df3-6cf6b6b878ce

import Mathlib
import Definitions.hex_2d.hex_ed.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevCount
import Definitions.hex_ff.hex_3a.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevAbelian
import Definitions.hex_72.hex_8b.Def_GroundTheory_GlobalFields_TateThesis_DegreeOneDensity
import Definitions.hex_78.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_Chebotarev
import Theorems.hex_96.hex_7a.Thm_GroundTheory_Global_summable_absNorm_rpow_neg_subtype


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IntermediateField AdeleBaseChange Filter Topology Set
noncomputable section
universe u
variable {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
namespace GroundTheory.Global
theorem _root_.solution {A : Set (HeightOneSpectrum (𝓞 E))}
    {T : Set (HeightOneSpectrum (𝓞 K))} (π : HeightOneSpectrum (𝓞 E) → HeightOneSpectrum (𝓞 K))
    (hπ : ∀ u ∈ A, π u ∈ T) (hN : ∀ u ∈ A, Ideal.absNorm u.asIdeal = Ideal.absNorm (π u).asIdeal)
    {n : ℕ} (hn : n ≠ 0) (hcard : ∀ v ∈ T, Nat.card {u // u ∈ A ∧ π u = v} = n) {s : ℝ}
    (hs : 1 < s) : A.primeIdealZetaSum s = n * T.primeIdealZetaSum s := by
  classical
  let p : A → T := fun u ↦ ⟨π u, hπ u u.2⟩
  have hcard' : ∀ v : T, Nat.card {u // p u = v} = n := by
    intro v
    rw [← hcard v.1 v.2]
    exact Nat.card_congr
      { toFun := fun u ↦ ⟨u.1.1, u.1.2, congrArg Subtype.val u.2⟩
        invFun := fun u ↦ ⟨⟨u.1, u.2.1⟩, Subtype.ext u.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hfin : ∀ v : T, Finite {u // p u = v} := fun v ↦
    Nat.finite_of_card_ne_zero (by rw [hcard']; exact hn)
  have hsumA := summable_absNorm_rpow_neg_subtype A hs
  rw [Set.primeIdealZetaSum_def, Set.primeIdealZetaSum_def,
    ← (Equiv.sigmaFiberEquiv p).tsum_eq,
    Summable.tsum_sigma'
      (f := fun q ↦ (Ideal.absNorm ((Equiv.sigmaFiberEquiv p) q).1.asIdeal : ℝ) ^ (-s))
      (fun v ↦ by have := hfin v; exact Summable.of_finite)
      ((Equiv.sigmaFiberEquiv p).summable_iff.mpr hsumA :),
    ← tsum_mul_left]
  refine tsum_congr fun v ↦ ?_
  have := hfin v
  let _ := Fintype.ofFinite {u // p u = v}
  rw [tsum_fintype]
  calc ∑ u : {u // p u = v}, (Ideal.absNorm (Equiv.sigmaFiberEquiv p ⟨v, u⟩).1.asIdeal : ℝ) ^ (-s)
      = ∑ _u : {u // p u = v}, (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-s) :=
        Finset.sum_congr rfl fun u _ ↦ by
          rw [Equiv.sigmaFiberEquiv_apply, hN u.1.1 u.1.2,
            show π u.1.1 = v.1 from congrArg Subtype.val u.2]
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hcard', nsmul_eq_mul]
end GroundTheory.Global
