-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Ht.SecLow.exists_chart_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:04:20.575546+00:00
-- url     : https://prove2.me/submissions/0f07ca6c-10df-407a-8ae9-837294e1917f

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_fc.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFormNotInCoordIdeal
import Definitions.hex_44.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightLowerBoundChartNorm
import Theorems.hex_3b.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CptIn_Intr_exists_form
import Theorems.hex_0f.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CptIn_Intr_ratMap_coe
import Theorems.hex_6d.hex_1b.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CptIn_Intr_ratMap_surjective
import Theorems.hex_7a.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_mem_of_aeval_eq_zero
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.SecLow
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp
  GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Flat.UnitChart GlobalTheory.CompanionTheory.Ar.Flat.CptIn.Intr
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.Ht.SecLow
theorem _root_.solution {L : Type} [Field L] (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k)
    (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (w : (Σ k, ι k) → L) (hw : w ∈ ptsOver L (mCoordIdeal y))
    (hwc : ∀ k, w ⟨k, c k⟩ ≠ 0) :
    ∃ e : chartRingZ y c →+* L, ∀ g : MRing ι,
      e (ratMap y c g) = aeval (fun p : Σ k, ι k => w p / w ⟨p.1, c p.1⟩) g := by
  let φw : MRing ι →+* L :=
    (aeval (fun p : Σ k, ι k => w p / w ⟨p.1, c p.1⟩) : MRing ι →ₐ[ℤ] L).toRingHom
  have hker : RingHom.ker (ratMap y c).toRingHom ≤ RingHom.ker φw := by
    intro g hg
    obtain ⟨m, G, hG, e⟩ := exists_form c g
    have hy0 : aeval (fun p : Σ k, ι k => y p / y ⟨p.1, c p.1⟩) g = 0 := by
      rw [← ratMap_coe]
      have : ratMap y c g = 0 := hg
      simp [this]
    have hG0 : aeval y G = 0 := by rw [← e Ω y hc, hy0, zero_mul]
    have hmem : G ∈ mCoordIdeal y := mem_of_aeval_eq_zero hG hG0
    have hwG : aeval w G = 0 := hw.2 G hmem
    have hprod : ∏ k, w ⟨k, c k⟩ ^ m k ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (hwc k)
    rw [← e L w hwc] at hwG
    exact (mul_eq_zero.1 hwG).resolve_right hprod
  refine ⟨(ratMap y c).toRingHom.liftOfSurjective (ratMap_surjective y c) ⟨φw, hker⟩, fun g => ?_⟩
  exact RingHom.liftOfRightInverse_comp_apply _ _ _ _ g
end GlobalTheory.CompanionTheory.Ar.Ht.SecLow
