-- Prove2me | solution 1 for LevelTowerAlt.exists_phiNormSq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:17:40.637638+00:00
-- url     : https://prove2.me/submissions/2ce68381-0e80-4682-ad2e-0ab5acd3ed79

import Mathlib
import Definitions.hex_08.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PeriodDecompositionNearBoundary
import Definitions.hex_4a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeCovolumePositiveStatement
import Definitions.hex_ab.hex_65.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumAndCuspWeightBoundsStatement
import Definitions.hex_53.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsExtendLinearIndependentOfSpanStatement
import Definitions.hex_03.hex_3b.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsPhiNormSq
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_ae.hex_4e.Thm_GlobalTheory_T_exists_extend_linearIndependent_of_span
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_mem_siegelUpperCoords
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_riemannThetaJointForm_apply
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_24.hex_09.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeAdd_apply_ea5c448a954c
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeAdd_apply_ea5c448a954c
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
noncomputable section
open LevelTowerAlt
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open GlobalTheory.CompanionTheory.Ar.RiemannLimit GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit
namespace LevelTowerAlt
theorem _root_.solution {O Ψ : Type} [CommRing O] [Fintype Ψ] {g m r : ℕ} [Nonempty Ψ]
    (ρ : O →+* Module.End ℂ (Fin g → ℂ)) (hb : (Fin g → ℂ) → (Fin g → ℂ) → ℂ) (I : AddSubgroup (Fin g → ℂ)) (κ : ℝ)
    (σ : Ψ → (O →+* ℂ)) (b : Ψ → Fin m → Fin g → ℂ) (v : Fin r → Fin g → ℂ) (hv : IsOFamily ρ I v)
    (hbi : ∀ τ, LinearIndependent ℂ (b τ)) (hbs : ∀ τ, Submodule.span ℂ (Set.range (b τ)) = eigSp ρ (σ τ))
    (hmem : ∀ τ a, eigComp ρ (σ τ) (v a) ∈ eigSp ρ (σ τ))
    (hli : ∀ τ, LinearIndependent ℂ fun a => eigComp ρ (σ τ) (v a)) : ∃ ν, PhiNormSq ρ hb I κ σ b ν := by
  classical
  have h1 := fun τ => GlobalTheory.T.exists_extend_linearIndependent_of_span g m r _ (b τ) (hli τ) (hbi τ) fun a => by rw [hbs]; exact hmem τ a
  obtain ⟨k, -, rfl, -⟩ := h1 (Classical.arbitrary Ψ)
  have h2 : ∀ τ, ∃ q : Fin k → Fin g → ℂ, (∀ c, q c ∈ eigSp ρ (σ τ)) ∧
      ∃ T : Matrix (Fin (r + k)) (Fin (r + k)) ℂ,
        (∀ i, Fin.append (fun a => eigComp ρ (σ τ) (v a)) q i = ∑ j, T j i • b τ j) ∧ T.det ≠ 0 := by
    intro τ
    obtain ⟨k', J, hk, hl⟩ := h1 τ
    obtain rfl : k' = k := by omega
    have hq : ∀ c, b τ (J c) ∈ eigSp ρ (σ τ) := fun c => by
      rw [← hbs]; exact Submodule.subset_span ⟨_, rfl⟩
    have hT : ∀ i, ∃ t : Fin (r + k') → ℂ,
        ∑ j, t j • b τ j = Fin.append (fun a => eigComp ρ (σ τ) (v a)) (fun c => b τ (J c)) i := by
      intro i
      rw [← Submodule.mem_span_range_iff_exists_fun, hbs]
      refine Fin.addCases (fun a => ?_) (fun c => ?_) i
      · rw [Fin.append_left]; exact hmem τ a
      · rw [Fin.append_right]; exact hq c
    choose t ht using hT
    refine ⟨_, hq, Matrix.of fun j i => t i j, fun i => (ht i).symm, fun hd => ?_⟩
    obtain ⟨l, hl0, hl1⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
    refine hl0 (funext (Fintype.linearIndependent_iff.1 hl l ?_))
    simp only [← ht, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_smul]
    have := congrFun hl1 j
    simp only [mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    rw [show ∑ i, l i * t i j = 0 from by rw [← this]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _,
      zero_smul]
  choose q hq T hT hd using h2
  exact ⟨_, r, k, rfl, v, q, T, hv, hq, hT, hd, rfl⟩
end LevelTowerAlt
