-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.RiemannTau.det_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:59:26.747865+00:00
-- url     : https://prove2.me/submissions/e907e1fa-d4a5-48e9-b9f0-a606ce934fae

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_ac.hex_71.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_EigProjRegNeZero
import Definitions.hex_33.hex_83.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PeriodHermitianTypeCompatibility
import Theorems.hex_7f.hex_ed.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RiemannTau_trace_mul_sesq
import Theorems.hex_bf.hex_b7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RiemannTau_sesq_smul_left
import Theorems.hex_95.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RiemannTau_sesq_sum_left
import Theorems.hex_fe.hex_da.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RiemannTau_exists_smul_eq_sum
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory.CompanionTheory.Ar.Flat.RiemannTau
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CompanionTheory.Ar.Flat.RiemannTau
theorem _root_.solution (D : Datum H) {I : Type} [Fintype I] [DecidableEq I] (e : I → D.La)
    (hcard : Fintype.card I = D.p + D.q) (he : LinearIndependent (𝓞 E) e) :
    (Matrix.of fun m n => sesq D (e m) (e n)).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 E)) v
  choose c hc using hd
  have hd0 : ((d : 𝓞 E) : E) ≠ 0 := by
    have := nonZeroDivisors.ne_zero d.2
    simpa using this
  have hcv : ∀ m, (c m : E) = ((d : 𝓞 E) : E) * v m := by
    intro m
    have := hc m
    rw [Algebra.smul_def] at this
    exact this
  set x : D.La := ∑ m, c m • e m with hx
  have h0 : ∀ n, sesq D x (e n) = 0 := by
    intro n
    have hvn := congrFun hv n
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply] at hvn
    rw [hx, sesq_sum_left]
    simp only [sesq_smul_left, hcv, _root_.mul_assoc]
    rw [← Finset.mul_sum, hvn, mul_zero]
  have h1 : ∀ (a : 𝓞 E) n, D.EF (a • x) (e n) = 0 := by
    intro a n
    have := trace_mul_sesq D a x (e n)
    rw [h0, mul_zero, map_zero] at this
    exact_mod_cast this.symm
  have h2 : ∀ y, sesq D x y = 0 := by
    intro y
    obtain ⟨b, f, hb, hbf⟩ := exists_smul_eq_sum D e hcard he y
    have h3 : ∀ a : 𝓞 E, D.EF (a • x) (b • y) = 0 := by
      intro a
      rw [hbf, map_sum]
      refine Finset.sum_eq_zero fun n _ => ?_
      obtain ⟨f', hf'⟩ := H.bar.surjective (f n)
      rw [← hf', ← D.adj, smul_smul]
      exact h1 _ n
    obtain ⟨b', rfl⟩ := H.bar.surjective b
    have hb' : b' ≠ 0 := fun h => hb (by simp [h])
    have h4 : sesq D (b' • x) y = 0 := by
      rw [sesq]
      refine Finset.sum_eq_zero fun k _ => ?_
      have := h3 (RingOfIntegers.basis E k)
      rw [← D.adj, smul_smul] at this
      rw [smul_smul, mul_comm (RingOfIntegers.basis E k), this]
      simp
    rw [sesq_smul_left] at h4
    exact (mul_eq_zero.1 h4).resolve_left (by simpa using hb')
  have h5 : x = 0 := by
    apply D.unimod.1
    rw [map_zero]
    ext y
    have := trace_mul_sesq D 1 x y
    rw [h2, mul_zero, map_zero, one_smul] at this
    simp only [LinearMap.zero_apply]
    exact_mod_cast this.symm
  have h6 := Fintype.linearIndependent_iff.1 he c h5.symm.symm
  apply hv0
  funext m
  have := hcv m
  rw [h6 m] at this
  simpa [hd0] using this.symm
end GlobalTheory.CompanionTheory.Ar.Flat.RiemannTau
