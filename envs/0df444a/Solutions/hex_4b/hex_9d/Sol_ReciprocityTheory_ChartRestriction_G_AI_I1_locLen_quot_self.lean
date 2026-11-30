-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AI.I1.locLen_quot_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:30:57.222653+00:00
-- url     : https://prove2.me/submissions/ac4486b8-8ac7-4ee2-abf9-40d2ae0d6198

import Definitions.hex_c1.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurvePt
import Definitions.hex_80.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurveFilt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {F : Type*} [Field F]
variable {R : Type*} [CommRing R]
namespace ReciprocityTheory.ChartRestriction.G.AI.I1
theorem _root_.solution (P : Ideal R) [hP : P.IsPrime] : locLen (R ⧸ P) ⟨P, hP⟩ = 1 := by
  unfold locLen
  rw [Module.length_eq_one_iff]
  change IsSimpleModule (Localization.AtPrime P) (LocalizedModule P.primeCompl (R ⧸ P))
  rw [isSimpleModule_iff_toSpanSingleton_surjective]
  constructor
  · refine ⟨⟨LocalizedModule.mk (Submodule.Quotient.mk 1) 1, 0, ?_⟩⟩
    rw [← LocalizedModule.zero_mk 1, Ne, LocalizedModule.mk_eq]
    rintro ⟨v, hv⟩
    rw [smul_zero, smul_zero, one_smul, Submonoid.smul_def, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero, smul_eq_mul, mul_one] at hv
    exact v.2 hv
  · intro x
    refine LocalizedModule.induction_on (fun m t => ?_) x
    intro hx y
    refine LocalizedModule.induction_on (fun n u => ?_) y
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ n
    have ha : a ∉ P := by
      intro haP
      apply hx
      rw [(Submodule.Quotient.mk_eq_zero P).mpr haP, LocalizedModule.zero_mk]
    have hau : a * (u : R) ∈ P.primeCompl := fun h => (hP.mem_or_mem h).elim ha u.2
    refine ⟨Localization.mk (b * t) ⟨a * u, hau⟩, ?_⟩
    rw [LinearMap.toSpanSingleton_apply, LocalizedModule.mk_smul_mk, LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    rw [one_smul, one_smul, Submonoid.smul_def, Submonoid.smul_def,
      ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul]
    congr 1
    simp only [smul_eq_mul, Submonoid.coe_mul]
    ring
end ReciprocityTheory.ChartRestriction.G.AI.I1
