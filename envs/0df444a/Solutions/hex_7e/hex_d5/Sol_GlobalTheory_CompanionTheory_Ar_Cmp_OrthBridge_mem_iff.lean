-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.OrthBridge.mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:09:57.734134+00:00
-- url     : https://prove2.me/submissions/55153806-44f0-45e4-b0b7-54440dc4984e

import Mathlib
import Definitions.hex_f8.hex_03.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_SimilitudeFactorFormGroupBoundedOfTestSupport
import Definitions.hex_ba.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasStatement
import Definitions.hex_86.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfB
import Definitions.hex_44.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfD
import Definitions.hex_ae.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPfB
import Definitions.hex_13.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableMonomialMulConjComplexGaussian
import Definitions.hex_bf.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagDomainCellCoordinates
import Theorems.hex_6b.hex_ed.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_OrthBridge_gramPos_iff
import Theorems.hex_07.hex_e3.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_OrthBridge_mat_nmat_toChart
import Theorems.hex_d3.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_mem_dom_of_gramPos
import Theorems.hex_01.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_orth_dom
import Theorems.hex_f9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_gramPos_posDef


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Matrix NumberField ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.Cmp
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.OrthBridge
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {Ψ : Type} [Fintype Ψ] {e : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Cmp.OrthBridge
theorem _root_.solution (X : Data E r) {x0 : Frame X.Ψ r} (ho : IsOrth X x0) {j : ℕ} (hp : X.p0 = r - j)
    (lab : Ψ ≃ X.Ψ) (q : LowEnt Ψ r ≃ Fin e) (z : Fin e → ℂ) :
    z ∈ cellDom j q ↔ toChart X lab q z ∈ OmF X x0 := by
  constructor
  · intro hz
    show cpt X x0 _ ∈ X.dom
    refine ExF.mem_dom_of_gramPos X fun τ => ?_
    obtain ⟨t, rfl⟩ := lab.surjective τ
    have h := hz t
    rw [InFlagDomain, ← mat_nmat_toChart X lab q z t, ← hp] at h
    refine ⟨?_, (gramPos_iff X ho hp _ _).2 h.2⟩
    show (mat x0 _ * mat (nmat X _) _).det ≠ 0
    rw [det_mul]
    exact mul_ne_zero (KU.orth_dom X ho _).1 h.1.ne_zero
  · intro hz t
    have hz' : cpt X x0 (toChart X lab q z) ∈ X.dom := hz
    have hd : (mat x0 (lab t) * mat (nmat X (toChart X lab q z)) (lab t)).det ≠ 0 := (hz' (lab t)).1
    have hP := (gramPos_iff X ho hp _ _).1 (X.gramPos_posDef hz' (lab t))
    rw [det_mul] at hd
    rw [mat_nmat_toChart] at hP hd
    rw [InFlagDomain, ← hp]
    exact ⟨isUnit_iff_ne_zero.2 (right_ne_zero_of_mul hd), hP⟩
end GlobalTheory.CompanionTheory.Ar.Cmp.OrthBridge
