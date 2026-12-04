-- Prove2me | solution 1 for PositivityTheory.Xgp.c_unif.flag_immersion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:35:46.483704+00:00
-- url     : https://prove2.me/submissions/6f0deedc-4029-4e28-bf9a-2f8c094e7d08

import Mathlib
import Definitions.hex_90.hex_7b.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_AnalyticAtFlagPt
import Definitions.hex_bc.hex_0b.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_NotMemOfEqTop
import Theorems.hex_30.hex_17.Thm_PositivityTheory_Xgp_c_unif_eq_zero_of_still
import Theorems.hex_e7.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_An_LocAn_det
import Theorems.hex_6b.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_An_LocAn_mul
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_3a.hex_d8.Thm_GroundTheory_Automorphic_HermitianForm_equivOfIsometry_apply
import Theorems.hex_52.hex_ac.Thm_GroundTheory_Automorphic_HermitianForm_restrict_apply
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_a0.hex_42.Thm_GroundTheory_Automorphic_finiteAdeleUnitaryEquiv_apply
import Theorems.hex_76.hex_44.Thm_GroundTheory_Automorphic_matrixCoords_zero
import Theorems.hex_78.hex_8f.Thm_GroundTheory_Automorphic_unitaryPiEquiv_apply
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_93.hex_5b.Thm_PositivityTheory_Xgp_W_IsPt_comp
import Theorems.hex_2e.hex_fc.Thm_PositivityTheory_Xgp_c_unif_eq_zero_of_lower
import Theorems.hex_3a.hex_7b.Thm_PositivityTheory_Xgp_c_unif_fderiv_mul_of
import Theorems.hex_0a.hex_a0.Thm_PositivityTheory_Xgp_c_unif_holoOn_at
import Theorems.hex_5f.hex_87.Thm_PositivityTheory_Xgp_c_unif_lower_left_zero
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] GroundTheory.Automorphic.HermitianForm.equivOfIsometry_apply
attribute [local simp] GroundTheory.Automorphic.HermitianForm.restrict_apply
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Automorphic.finiteAdeleUnitaryEquiv_apply
attribute [local simp] GroundTheory.Automorphic.matrixCoords_zero
attribute [local simp] GroundTheory.Automorphic.unitaryPiEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


section
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
noncomputable section
namespace PositivityTheory.Xgp.c_unif
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} {M : FlagModel y Ψ N j} {n d : ℕ} {BM : BaseMetric M n}
private theorem isBlockDiag_mul' {A B : Matrix (Fin N) (Fin N) ℂ} (hA : IsBlockDiag j A) (hB : IsBlockDiag j B) :
    IsBlockDiag j (A * B) := by
  intro a b hab
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases h : ((a : ℕ) < N - j ↔ (c : ℕ) < N - j)
  · rw [hB c b (fun h' => hab (h.trans h')), mul_zero]
  · rw [hA a c h, zero_mul]
end PositivityTheory.Xgp.c_unif
end
end

set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_unif
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} {M : FlagModel y Ψ N j} {n d : ℕ} {BM : BaseMetric M n}
namespace PositivityTheory.Xgp.c_unif
theorem _root_.solution (FA : FlagAn BM d) {σ : FA.S.X → FA.Re.R.X} (hσ : HoloMap FA.S.A FA.Re.R.A σ)
    (hinj : ∀ x k m, x ∈ (FA.S.A.chart k).source → σ x ∈ (FA.Re.R.A.chart m).source →
      Function.Injective (fderiv ℂ (FA.Re.R.A.chart m ∘ σ ∘ (FA.S.A.chart k).symm) (FA.S.A.chart k x)))
    {l : Fin BM.q} {Vb : Set BM.Rb.X} {Pi : Ψ → BM.Rb.X → Matrix (Fin N) (Fin N) ℂ}
    (hPi : IsPeriodOn BM.Rb.A j Vb Pi (BM.G l)) {W : Set FA.S.X} (hW : IsOpen W) {x : FA.S.X} (hx : x ∈ W)
    (hl : FA.pr x ∈ BM.O l) (hVb : FA.pr x ∈ Vb)
    {h₀ : Ψ → Matrix (Fin N) (Fin N) ℂ} {L : Ψ → FA.S.X → Matrix (Fin N) (Fin N) ℂ}
    (hh₀ : ∀ τ, IsBlockDiag j (h₀ τ) ∧ (h₀ τ).det ≠ 0)
    (hL : ∀ τ a b, FA.S.A.HoloOn W fun x' => L τ x' a b) (hLb : ∀ τ x', IsBlockDiag j (L τ x') ∧ IsLowerUni (L τ x'))
    (ho : ∀ x' ∈ W, SameOrbit (FA.Re.R.lift (σ x) (σ x'))
      (FC.flagPt M (BM.F l) (FC.bvec BM l (FA.pr x')) fun τ => h₀ τ * L τ x'))
    (himm : ∀ k, FA.pr x ∈ (BM.Rb.A.chart k).source → ∀ v : Fin n → ℂ,
      (∀ τ (a b : Fin N), N - j ≤ (a : ℕ) → (b : ℕ) < N - j → ((Pi τ (FA.pr x))⁻¹ * Matrix.of fun a b =>
        fderiv ℂ (fun w => Pi τ ((BM.Rb.A.chart k).symm w) a b) (BM.Rb.A.chart k (FA.pr x)) v) a b = 0) → v = 0) :
    IsFlagImmersionAt FA.S.A (fun τ x' => Pi τ (FA.pr x') * (h₀ τ * L τ x')) x := by
  intro k hk v hv
  obtain ⟨kb, hkb⟩ := BM.Rb.A.cover (FA.pr x)
  have hφ0 : (FA.S.A.chart k).symm (FA.S.A.chart k x) = x := (FA.S.A.chart k).left_inv hk
  have hu0 : FA.S.A.chart k x ∈ (FA.S.A.chart k).target ∩
      (FA.S.A.chart k).symm ⁻¹' (FA.pr ⁻¹' (BM.Rb.A.chart kb).source) :=
    ⟨(FA.S.A.chart k).map_source hk, by simp only [Set.mem_preimage, hφ0]; exact hkb⟩
  have hβd : DifferentiableAt ℂ (BM.Rb.A.chart kb ∘ FA.pr ∘ (FA.S.A.chart k).symm) (FA.S.A.chart k x) :=
    (FA.pr_holo.2 k kb _ hu0).differentiableAt
  have hopen : IsOpen ((FA.S.A.chart k).target ∩
      (FA.S.A.chart k).symm ⁻¹' (FA.pr ⁻¹' (BM.Rb.A.chart kb).source)) :=
    (FA.S.A.chart k).continuousOn_symm.isOpen_inter_preimage (FA.S.A.chart k).open_target
      ((BM.Rb.A.chart kb).open_source.preimage FA.pr_holo.1)
  have hchain : ∀ τ a b, fderiv ℂ (fun u => Pi τ (FA.pr ((FA.S.A.chart k).symm u)) a b) (FA.S.A.chart k x) =
      (fderiv ℂ (fun w => Pi τ ((BM.Rb.A.chart kb).symm w) a b) (BM.Rb.A.chart kb (FA.pr x))).comp
        (fderiv ℂ (BM.Rb.A.chart kb ∘ FA.pr ∘ (FA.S.A.chart k).symm) (FA.S.A.chart k x)) ∧
      DifferentiableAt ℂ (fun u => Pi τ (FA.pr ((FA.S.A.chart k).symm u)) a b) (FA.S.A.chart k x) := by
    intro τ a b
    have hG := (holoOn_at (hPi.2.1 τ a b) hVb hkb).differentiableAt
    have hG' : DifferentiableAt ℂ (fun w => Pi τ ((BM.Rb.A.chart kb).symm w) a b)
        ((BM.Rb.A.chart kb ∘ FA.pr ∘ (FA.S.A.chart k).symm) (FA.S.A.chart k x)) := by
      simpa only [Function.comp, hφ0] using hG
    have heq : (fun u => Pi τ (FA.pr ((FA.S.A.chart k).symm u)) a b) =ᶠ[𝓝 (FA.S.A.chart k x)]
        (fun w => Pi τ ((BM.Rb.A.chart kb).symm w) a b) ∘ (BM.Rb.A.chart kb ∘ FA.pr ∘ (FA.S.A.chart k).symm) := by
      filter_upwards [hopen.mem_nhds hu0] with u hu
      simp only [Function.comp, (BM.Rb.A.chart kb).left_inv hu.2]
    refine ⟨?_, (hG'.comp _ hβd).congr_of_eventuallyEq heq⟩
    rw [heq.fderiv_eq, fderiv_comp _ hG' hβd]
    simp only [Function.comp, hφ0]
  have hLd : ∀ τ a b, DifferentiableAt ℂ (fun u => L τ ((FA.S.A.chart k).symm u) a b) (FA.S.A.chart k x) :=
    fun τ a b => (holoOn_at (hL τ a b) hx hk).differentiableAt
  have hLconst : ∀ τ (a b : Fin N), (a ≤ b ∨ ¬((a : ℕ) < N - j ↔ (b : ℕ) < N - j)) →
      fderiv ℂ (fun u => L τ ((FA.S.A.chart k).symm u) a b) (FA.S.A.chart k x) v = 0 := by
    intro τ a b hab
    have : (fun u => L τ ((FA.S.A.chart k).symm u) a b) = fun _ => if a = b then (1 : ℂ) else 0 := by
      funext u
      rcases hab with hab | hab
      · rcases hab.lt_or_eq with h | h
        · rw [(hLb τ _).2.2 a b h, if_neg h.ne]
        · subst h; rw [(hLb τ _).2.1 a, if_pos rfl]
      · have hne : a ≠ b := by rintro rfl; exact hab Iff.rfl
        rw [(hLb τ _).1 a b hab, if_neg hne]
    rw [this]; simp
  have hprod : ∀ τ, (Matrix.of fun a b => fderiv ℂ (fun u => (Pi τ (FA.pr ((FA.S.A.chart k).symm u)) *
      (h₀ τ * L τ ((FA.S.A.chart k).symm u))) a b) (FA.S.A.chart k x) v) =
      (Matrix.of fun a b => fderiv ℂ (fun u => Pi τ (FA.pr ((FA.S.A.chart k).symm u)) a b) (FA.S.A.chart k x) v) *
        (h₀ τ * L τ x) +
      Pi τ (FA.pr x) * (h₀ τ * Matrix.of fun a b => fderiv ℂ (fun u => L τ ((FA.S.A.chart k).symm u) a b)
        (FA.S.A.chart k x) v) := by
    intro τ
    have hQd : ∀ a b, DifferentiableAt ℂ (fun u => (h₀ τ * L τ ((FA.S.A.chart k).symm u)) a b) (FA.S.A.chart k x) := by
      intro a b
      simp only [Matrix.mul_apply]
      exact DifferentiableAt.fun_sum fun c _ => (differentiableAt_const _).mul (hLd τ c b)
    rw [fderiv_mul_of (fun a b => (hchain τ a b).2) hQd v,
      fderiv_mul_of (P := fun _ => h₀ τ) (fun a b => differentiableAt_const _) (hLd τ) v]
    have h0 : (Matrix.of fun a b => fderiv ℂ (fun _ : Fin (d+1) → ℂ => h₀ τ a b) (FA.S.A.chart k x) v) = 0 := by
      ext a b; simp
    rw [h0, Matrix.zero_mul, zero_add, hφ0]
  have hdet : ∀ τ, IsUnit (Pi τ (FA.pr x)).det := fun τ => (hPi.2.2 τ _ hVb).1.1
  have hLdet : ∀ τ (x' : FA.S.X), (L τ x').det = 1 := by
    intro τ x'
    rw [Matrix.det_of_lowerTriangular]
    · simp [(hLb τ x').2.1]
    · intro a b hab; exact (hLb τ x').2.2 a b hab
  have hHdet : ∀ τ, (h₀ τ * L τ x).det ≠ 0 := fun τ => by
    rw [Matrix.det_mul, hLdet, mul_one]; exact (hh₀ τ).2
  set dP : Ψ → Matrix (Fin N) (Fin N) ℂ := fun τ => Matrix.of fun a b =>
    fderiv ℂ (fun u => Pi τ (FA.pr ((FA.S.A.chart k).symm u)) a b) (FA.S.A.chart k x) v with hdP
  set dL : Ψ → Matrix (Fin N) (Fin N) ℂ := fun τ => Matrix.of fun a b =>
    fderiv ℂ (fun u => L τ ((FA.S.A.chart k).symm u) a b) (FA.S.A.chart k x) v with hdL
  have hdLbd : ∀ τ, IsBlockDiag j (dL τ) := fun τ a b hab => hLconst τ a b (Or.inr hab)
  have hkey : ∀ τ, ((h₀ τ * L τ x)⁻¹ * ((Pi τ (FA.pr x))⁻¹ * dP τ * (h₀ τ * L τ x) + h₀ τ * dL τ)).BlockTriangular id := by
    intro τ
    have h1 := hv τ
    have h2 : (Pi τ (FA.pr x) * (h₀ τ * L τ x))⁻¹ * (dP τ * (h₀ τ * L τ x) + Pi τ (FA.pr x) * (h₀ τ * dL τ)) =
        (h₀ τ * L τ x)⁻¹ * ((Pi τ (FA.pr x))⁻¹ * dP τ * (h₀ τ * L τ x) + h₀ τ * dL τ) := by
      rw [Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.mul_add (Pi τ (FA.pr x))⁻¹,
        ← Matrix.mul_assoc (Pi τ (FA.pr x))⁻¹ (Pi τ (FA.pr x)), Matrix.nonsing_inv_mul _ (hdet τ), Matrix.one_mul,
        ← Matrix.mul_assoc (Pi τ (FA.pr x))⁻¹ (dP τ)]
    rw [← h2, ← hprod τ]
    exact h1
  have hll : ∀ τ (a b : Fin N), N - j ≤ (a : ℕ) → (b : ℕ) < N - j → ((Pi τ (FA.pr x))⁻¹ * dP τ) a b = 0 :=
    fun τ => lower_left_zero (isBlockDiag_mul' (hh₀ τ).1 (hLb τ x).1) (hHdet τ) (isBlockDiag_mul' (hh₀ τ).1 (hdLbd τ)) (hkey τ)
  have hdP' : ∀ τ, dP τ = Matrix.of fun a b => fderiv ℂ (fun w => Pi τ ((BM.Rb.A.chart kb).symm w) a b)
      (BM.Rb.A.chart kb (FA.pr x)) (fderiv ℂ (BM.Rb.A.chart kb ∘ FA.pr ∘ (FA.S.A.chart k).symm) (FA.S.A.chart k x) v) := by
    intro τ; ext a b
    simp only [hdP, Matrix.of_apply, (hchain τ a b).1, ContinuousLinearMap.comp_apply]
  have hβ : fderiv ℂ (BM.Rb.A.chart kb ∘ FA.pr ∘ (FA.S.A.chart k).symm) (FA.S.A.chart k x) v = 0 :=
    himm kb hkb _ fun τ a b ha hb => by rw [← hdP' τ]; exact hll τ a b ha hb
  have hdP0 : ∀ τ, dP τ = 0 := by
    intro τ; rw [hdP' τ, hβ]; ext a b; simp
  have hdL0 : ∀ τ, dL τ = 0 := by
    intro τ
    refine eq_zero_of_lower (hLb τ x).2 (fun a b hab => hLconst τ a b (Or.inl hab)) ?_
    have h3 := hkey τ
    rw [hdP0 τ, Matrix.mul_zero, Matrix.zero_mul, zero_add, Matrix.mul_inv_rev, Matrix.mul_assoc,
      ← Matrix.mul_assoc (h₀ τ)⁻¹ (h₀ τ), Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hh₀ τ).2),
      Matrix.one_mul] at h3
    exact h3
  exact eq_zero_of_still FA hσ hinj hW hx hl hL ho hk hkb hβ fun τ a b => by
    have := congrFun (congrFun (hdL0 τ) a) b
    simpa [hdL] using this
end PositivityTheory.Xgp.c_unif
