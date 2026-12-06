-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_upper_of_veryAmple_73db2a5548eb
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:13:33.419896+00:00
-- url     : https://prove2.me/submissions/ac5f6e78-3a33-419b-b66a-57064953a43e

import Mathlib
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_99.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NefRR_f3eaf21d18fd7df8
import Definitions.hex_90.hex_1b.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__ProjLineLimit_d0f80322312d4c63
import Definitions.hex_1b.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartLatticeLeSpanNorm
import Definitions.hex_7e.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartLatticeSpanTwistShift
import Definitions.hex_a2.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinrankChartLatQShiftLe
import Definitions.hex_d6.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalChartLattice
import Definitions.hex_6d.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCoordNeZero
import Definitions.hex_b4.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_KleimanGenericPointSectionInput
import Definitions.hex_ce.hex_42.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_KleimanInputNefAmpleSectionCount
import Definitions.hex_f5.hex_bb.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KTwins
import Definitions.hex_ed.hex_b2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_SiuaKodOf
import Definitions.hex_5a.hex_07.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_SiubOf
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_9b.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleEmbedSections
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_0e.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftSectionBound
import Definitions.hex_08.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftQuotientBound
import Definitions.hex_de.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHyperplaneQuotientBound
import Definitions.hex_56.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDiagonalSectionDifference
import Definitions.hex_44.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionLatticeFinite
import Definitions.hex_23.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_TendstoFinrankVeryAmple
import Theorems.hex_23.hex_b2.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_eventually_le_of_growth_bc855e0c98e3
import Theorems.hex_4a.hex_df.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_finrank_secOver_mono_00712820745e
import Theorems.hex_39.hex_d0.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_secOver_segre_baaad320471b
import Theorems.hex_52.hex_bb.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_smul_add_nonneg_68ca52d3b2a8
import Theorems.hex_b2.hex_f7.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_tendsto_finrank_veryAmple_85a1cf74810c
import Theorems.hex_cf.hex_49.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreBase_proof_5320619fb753
import Theorems.hex_e5.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreDim_proof_ceb3df1451df
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPolynomial Filter Topology
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver mIdealOver chartRingOver)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2 (IsModelWithBase VeryAmple MultipleVeryAmple IsNef baseDeg pullDeg)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.NefVolume
variable {F : Type} [Field F] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [Algebra F Ω]
theorem solution {y : (Σ k, ι k) → Ω} (hnz : ∀ k, ∃ i, y ⟨k, i⟩ ≠ 0) {d : ℕ} {a : K → ℤ}
    (hd : FieldNumbers.relDim (mIdealOver F y) = ((d + 1 : ℕ) : WithBot (WithTop ℤ)))
    (hfd : ∀ b, FiniteDimensional F (secOver F y b)) {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m)
    (hva : VeryAmple F (Kleiman.SectionsOverLocalization.segreJoin y)
      ((p • pullDeg (K₁ := Unit) a) + (m : ℤ) • baseDeg (Sum.inl () : Unit ⊕ K))) :
    ∀ ε > 0, ∀ᶠ τ : ℕ in atTop,
      (Module.finrank F (secOver F y ((τ : ℤ) • a)) : ℝ) / (τ : ℝ) ^ (d + 1) ≤
        (NumbersDVR.intNum F (mIdealOver F (Kleiman.SectionsOverLocalization.segreJoin y))
            (fun _ : Fin (d + 1) => (p • pullDeg (K₁ := Unit) a) + (m : ℤ) • baseDeg (Sum.inl () : Unit ⊕ K)) : ℝ) /
          ((d + 1).factorial : ℝ) / (p : ℝ) ^ (d + 1) + ε := by
  have hmod := (Kleiman.SectionsOverLocalization.SegreBase.proof F K ι Ω y hnz).1
  have hdim := (Kleiman.SectionsOverLocalization.SegreDim.proof F K ι Ω y hnz).trans hd
  have hu := tendsto_finrank_veryAmple hmod hdim hva
  refine eventually_le_of_growth hp hu ?_
  set A : ℤ := ∑ k, |a k| with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hak : ∀ k, -A ≤ a k := fun k =>
    (neg_le_neg (Finset.single_le_sum (f := fun k => |a k|) (fun k _ => abs_nonneg _)
      (Finset.mem_univ k))).trans (neg_abs_le _)
  filter_upwards [eventually_ge_atTop (p * p * A.toNat)] with τ hτ
  rw [secOver_segre y hnz a]
  have hfin := hfd ((((τ / p + 1) * p : ℕ) : ℤ) • a + fun _ => ((((τ / p + 1) * m : ℕ)) : ℤ))
  refine Nat.cast_le.2 (finrank_secOver_mono hnz (fun k => ?_) hfin)
  have hdiv := Nat.div_add_mod τ p
  have hlt := Nat.mod_lt τ (by omega : p > 0)
  set t := τ / p with ht
  have htA : p * A.toNat ≤ t := (Nat.le_div_iff_mul_le (by omega)).2 (by
    rw [show p * A.toNat * p = p * p * A.toNat by ring]
    exact hτ)
  have hAn : (A.toNat : ℤ) = A := Int.toNat_of_nonneg hA0
  have h1 : (τ : ℤ) = p * t + ((τ % p : ℕ) : ℤ) := by exact_mod_cast hdiv.symm
  have h2 : ((τ % p : ℕ) : ℤ) < p := by exact_mod_cast hlt
  have h3 : (0 : ℤ) ≤ ((τ % p : ℕ) : ℤ) := Int.natCast_nonneg _
  have e1 : (((t + 1) * p : ℕ) : ℤ) = p * t + p := by push_cast; ring
  have h4 : (p : ℤ) * A ≤ (((t + 1) * m : ℕ) : ℤ) := by
    have h5 : t ≤ (t + 1) * m := by nlinarith
    have h6 : p * A.toNat ≤ (t + 1) * m := htA.trans h5
    rw [← hAn]
    exact_mod_cast h6
  have key := smul_add_nonneg (a := a k) (A := A) (r := (((t + 1) * p : ℕ) : ℤ) - τ) (p := p)
    (n := (((t + 1) * m : ℕ) : ℤ)) (hak k) hA0 (by rw [e1, h1]; linarith) (by rw [e1, h1]; linarith) h4
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have e2 : ((((t + 1) * p : ℕ) : ℤ) - τ) * a k = (((t + 1) * p : ℕ) : ℤ) * a k - τ * a k := by ring
  linarith
