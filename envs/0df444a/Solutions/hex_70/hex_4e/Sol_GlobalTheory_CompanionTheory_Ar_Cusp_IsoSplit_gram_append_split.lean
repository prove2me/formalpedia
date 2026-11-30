-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.IsoSplit.gram_append_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:19:56.985024+00:00
-- url     : https://prove2.me/submissions/c30c8145-c80a-409a-94cf-599bc4a17339

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_56.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodLimit
import Definitions.hex_e9.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIsChart
import Definitions.hex_4a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeCovolumePositiveStatement
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_38.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsEigenComponentPolynomialStatement
import Definitions.hex_bd.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenComponentSpanRelIndexCriterion
import Theorems.hex_b1.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_IsoSplit_gram_append_of_frame
import Theorems.hex_9c.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_IsoSplit_exists_eigLin
import Theorems.hex_52.hex_60.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_IsoSplit_eigComp_adjoint
import Theorems.hex_d1.hex_77.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_IsoSplit_eigComp_mem_span
import Theorems.hex_0d.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_IsoSplit_eigComp_span_le
import Theorems.hex_eb.hex_5b.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_IsoSplit_ip_eigComp_eq_zero
import Theorems.hex_ea.hex_dd.Thm_GlobalTheory_CompanionTheory_Relay_riemann_lattice_eigen_projection
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_9b.hex_07.Thm_GlobalTheory_T_riemann_lattice_eigen_projection
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_mem_siegelUpperCoords
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_riemannThetaJointForm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.mem_siegelUpperCoords
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.riemannThetaJointForm_apply



set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open GlobalTheory.CompanionTheory.Ar.RiemannLimit GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.IsoSplit
namespace GlobalTheory.CompanionTheory.Ar.Cusp.IsoSplit
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (g : ℕ) (Λ : Type) [AddCommGroup Λ] [Module (𝓞 E) Λ] (R : RiemLat E g Λ) (I : Submodule (𝓞 E) Λ) (s₀ : 𝓞 E →+* ℂ) (r k : ℕ) (y : Fin r → Λ) (q p : Fin k → Fin g → ℂ), (∀ a, y a ∈ I) → (Submodule.span (𝓞 E) (Set.range y)).toAddSubgroup.relIndex I.toAddSubgroup ≠ 0 → (∀ c, q c ∈ eigSp R.B s₀) → (∀ c, p c - q c ∈ Submodule.span ℂ (R.P '' (I : Set Λ))) → (∀ c, ∀ x ∈ I, R.ip (R.P x) (p c) = 0) → (R.gram (Fin.append (fun a => eigComp R.B s₀ (R.P (y a))) q)).det = (R.gram fun a => eigComp R.B s₀ (R.P (y a))).det * (Matrix.of fun c c' => R.ip (p c) (q c')).det := by
  intro E _ _ _ g Λ _ _ R I s₀ r k y q p hy hidx hq hpq hp
  classical
  obtain ⟨-, -, h1, -, -⟩ := GlobalTheory.T.riemann_lattice_eigen_projection E g Λ Unit R
  obtain ⟨L, hL⟩ := exists_eigLin R s₀
  have hqfix : ∀ c, eigComp R.B s₀ (q c) = q c := fun c => (h1 s₀).2.1 _ (hq c)
  have hdiff : ∀ c, q c - eigComp R.B s₀ (p c) ∈
      Submodule.span ℂ (Set.range fun a => eigComp R.B s₀ (R.P (y a))) := by
    intro c
    have h := eigComp_span_le R I s₀ y hidx (hpq c)
    have e : q c - eigComp R.B s₀ (p c) = -eigComp R.B s₀ (p c - q c) := by
      rw [← hL (p c - q c), map_sub, hL, hL, hqfix, neg_sub]
    rw [e]
    exact Submodule.neg_mem _ h
  choose l hl using fun c => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hdiff c)
  refine gram_append_of_frame R _ q (fun c => eigComp R.B s₀ (p c)) (Matrix.of l) _ ?_ ?_ ?_
  · intro c
    simp only [Matrix.of_apply]
    rw [hl c, add_sub_cancel]
  · intro c a
    exact ip_eigComp_eq_zero R I s₀ (hp c)
      (eigComp_mem_span R I s₀ (Submodule.subset_span ⟨y a, hy a, rfl⟩))
  · intro c c'
    rw [← eigComp_adjoint, hqfix]
    rfl
end GlobalTheory.CompanionTheory.Ar.Cusp.IsoSplit
