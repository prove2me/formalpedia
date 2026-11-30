-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FibreCount.plucker_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:26:26.344745+00:00
-- url     : https://prove2.me/submissions/858c5bd9-af12-402d-9e93-5e8403ff2649

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_ff.hex_77.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SameOrbitRefl
import Definitions.hex_15.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsImg
import Definitions.hex_b5.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishingStatement
import Definitions.hex_a5.hex_16.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPointsStatement
import Definitions.hex_1e.hex_08.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticFirstStatement
import Definitions.hex_db.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticThirdStatement
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_ec.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Values
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_55.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticFifth
import Theorems.hex_36.hex_da.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_isValueAt_of_regAt
import Theorems.hex_80.hex_72.Thm_P2M_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_isValueAt_sum__56e81b20b3bc
import Theorems.hex_b3.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isValueAt_mul_d91c22cfe178
import Theorems.hex_54.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isValueAt_one_841979791225
import Theorems.hex_8c.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isValueAt_zero_4d4e53901f14
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FibreCount
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} {N j : ℕ} {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)] {Φ' : Type} [Field Φ']
  {y' : (Σ k, ι' k) → Φ'}
namespace GlobalTheory.CompanionTheory.Ar.PB.FibreCount
theorem _root_.solution (M : FlagModel y Ψ N j) {F : FrameData ι Ψ N M.Ω M.blk} (hF : M.IsFrame F)
    {b : (Σ k, baseIdx ι M.blk k) → ℂ} (hb : b ∈ mcPts (mCoordIdeal M.x)) (hg : M.GoodAt F (mCoordIdeal b))
    {p : Ψ × Fin N} {k : K} (hp : M.blk p = some k) (P : Finset (Fin N) → ℂ)
    (hP : ∀ I, ¬ IsStepRows N j p.2 I → P I = 0)
    (h0 : ∀ m : ι k, ∑ I, valAt M.x (F.u ⟨k, m⟩ I) b * P I = 0) (I : Finset (Fin N)) : P I = 0 := by
  by_cases hI : IsStepRows N j p.2 I
  swap
  · exact hP I hI
  have key : ∀ I', IsStepRows N j p.2 I' →
      ∑ m : ι k, valAt M.x (F.u' I ⟨k, m⟩) b * valAt M.x (F.u ⟨k, m⟩ I') b = if I = I' then 1 else 0 := fun I' hI' => by
    have hv := isValueAt_sum' (x := M.x) (z := b) Finset.univ (fun m : ι k => F.u' I ⟨k, m⟩ * F.u ⟨k, m⟩ I')
      (fun m => valAt M.x (F.u' I ⟨k, m⟩) b * valAt M.x (F.u ⟨k, m⟩ I') b)
      (fun m => isValueAt_mul (isValueAt_of_regAt hb (hg.2.1 _ _).2) (isValueAt_of_regAt hb (hg.2.1 _ _).1))
    rw [hF.2.2.1 p k hp I I' hI hI'] at hv
    by_cases e : I = I'
    · rw [if_pos e] at hv ⊢
      exact isValueAt_one hb hv
    · rw [if_neg e] at hv ⊢
      exact isValueAt_zero hb hv
  calc P I = ∑ I', (if I = I' then 1 else 0) * P I' := by simp
    _ = ∑ I', (∑ m : ι k, valAt M.x (F.u' I ⟨k, m⟩) b * valAt M.x (F.u ⟨k, m⟩ I') b) * P I' :=
        Finset.sum_congr rfl fun I' _ => by
          by_cases hI' : IsStepRows N j p.2 I'
          · rw [key I' hI']
          · rw [hP I' hI', mul_zero, mul_zero]
    _ = ∑ m : ι k, valAt M.x (F.u' I ⟨k, m⟩) b * ∑ I', valAt M.x (F.u ⟨k, m⟩ I') b * P I' := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
    _ = 0 := Finset.sum_eq_zero fun m _ => by rw [h0 m, mul_zero]
end GlobalTheory.CompanionTheory.Ar.PB.FibreCount
