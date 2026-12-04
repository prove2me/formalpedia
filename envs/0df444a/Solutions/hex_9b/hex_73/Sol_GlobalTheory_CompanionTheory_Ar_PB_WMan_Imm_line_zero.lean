-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WMan.Imm.line_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:02:07.00707+00:00
-- url     : https://prove2.me/submissions/0e698882-e700-4f6b-887a-ea090746789d

import Mathlib
import Definitions.hex_35.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBaseChart
import Definitions.hex_d2.hex_62.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartSecondStatement
import Definitions.hex_f1.hex_46.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartFourthStatement
import Definitions.hex_03.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartNinth
import Theorems.hex_01.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Imm_stepOf_lastCol
import Theorems.hex_aa.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Imm_lowRead_none
import Theorems.hex_72.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Imm_fst_deriv
import Theorems.hex_dd.hex_60.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Imm_snd_deriv
import Theorems.hex_ad.hex_88.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Imm_wPhi_diff
import Theorems.hex_65.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_unique
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_c7.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_unique
import Theorems.hex_1a.hex_12.Thm_GlobalTheory_T_flag_adjacent_chart_fourth
import Theorems.hex_84.hex_87.Thm_GlobalTheory_T_flag_adjacent_chart_second
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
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



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WMan GlobalTheory.CompanionTheory.Ar.PB.WMan.Imm
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} {M : FlagModel y Ψ N j} {n d : ℕ}
  {Rb : AnLogRes (mCoordIdeal M.x) ⊤ n} {τ : Ψ} {a b : Fin N} {k₀ : K} {ca cb : Fin N}
  {F : FrameData ι Ψ N M.Ω M.blk} {kb : Fin Rb.A.n} {V : Set (Fin n → ℂ)}
  {bl : (Fin n → ℂ) → (Σ k, baseIdx ι M.blk k) → ℂ} {r : ((Σ k, baseIdx ι M.blk k) → ℂ) → Rb.X}
  {h : Ψ → Matrix (Fin N) (Fin N) ℂ} {ε : Fin n ⊕ LowIdx Ψ N j ⊕ Unit ≃ Fin (d + 2)}
namespace GlobalTheory.CompanionTheory.Ar.PB.WMan.Imm
theorem _root_.solution (hc : IsWCtx M Rb τ a b k₀ ca cb d F kb V bl r h) {w : Fin (d + 2) → ℂ} (hw : w ∈ wD ε V)
    (p : (o : Option K) → ι (o.getD k₀)) (hp : ∀ o, wPhi M F bl h ε k₀ τ ca cb w ⟨o, p o⟩ ≠ 0)
    {D : (Fin (d + 2) → ℂ) →L[ℂ] (Σ o : Option K, ι (o.getD k₀)) → ℂ}
    (hD : HasFDerivAt (fun w' => affCoord p (wPhi M F bl h ε k₀ τ ca cb w')) D w)
    {v : Fin (d + 2) → ℂ} (hv : D v = 0) (hb0 : wB ε v = 0) : v = 0 := by
  have hE := GlobalTheory.T.flag_adjacent_chart_second K ι Φ y Ψ N j M n d Rb τ a b k₀ ca cb F kb V bl r h ε hc
  have hR := GlobalTheory.T.flag_adjacent_chart_fourth K ι Φ y Ψ N j M n d Rb τ a b k₀ ca cb F kb V bl r h ε hc
  have hwB : ∀ s : ℂ, wB ε (w + s • v) = wB ε w := fun s => by
    funext i
    have : v (ε (Sum.inl i)) = 0 := congrFun hb0 i
    simp [wB, this]
  have hmem : ∀ s : ℂ, w + s • v ∈ wD ε V := fun s => by
    show wB ε (w + s • v) ∈ V
    rw [hwB]
    exact hw
  have hcurve : HasDerivAt (fun s : ℂ => w + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add w
  have h00 : w = (fun s : ℂ => w + s • v) 0 := by simp
  have hdZ : HasDerivAt (fun s : ℂ => affCoord p (wPhi M F bl h ε k₀ τ ca cb (w + s • v))) 0 0 := by
    have := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hD hcurve h00
    rw [hv] at this
    exact this
  have hcZ : ∀ q, ContinuousAt (fun s : ℂ => wPhi M F bl h ε k₀ τ ca cb (w + s • v) q) 0 := fun q =>
    ContinuousAt.comp_of_eq (g := fun w' => wPhi M F bl h ε k₀ τ ca cb w' q) (wPhi_diff hc hw q).continuousAt
      hcurve.continuousAt h00.symm
  have hZ0 : wPhi M F bl h ε k₀ τ ca cb (w + (0 : ℂ) • v) = wPhi M F bl h ε k₀ τ ca cb w := by simp
  have hp0 : ∀ o, wPhi M F bl h ε k₀ τ ca cb (w + (0 : ℂ) • v) ⟨o, p o⟩ ≠ 0 := fun o => by
    rw [hZ0]
    exact hp o
  have hO := (hR w hw).1
  have hbw : baseOf M k₀ (wPhi M F bl h ε k₀ τ ca cb w) = bl (wB ε w) := (hE.2 w hw).2.1
  have hfst : ∀ (p' : Ψ × Fin N) (k : K), M.blk p' = some k → twMinor M F (bl (wB ε w)) p'.2 k (h p'.1)⁻¹
      (fstPt k₀ (wPhi M F bl h ε k₀ τ ca cb (w + (0 : ℂ) • v))) (stepCols N j p'.2) ≠ 0 := fun p' k hk => by
    have := hO.2.2.2.1 p' k hk
    rw [hbw] at this
    rw [hZ0]
    exact this
  have hsnd : twMinor M F (bl (wB ε w)) a k₀ (h τ)⁻¹
      (sndPt k₀ (wPhi M F bl h ε k₀ τ ca cb (w + (0 : ℂ) • v))) (stepCols N j a) ≠ 0 := by
    have := hO.2.2.2.2
    rw [hbw] at this
    rw [hZ0]
    exact this
  have hbase : ∀ s : ℂ, baseOf M k₀ (wPhi M F bl h ε k₀ τ ca cb (w + s • v)) = bl (wB ε w) := fun s => by
    rw [(hE.2 _ (hmem s)).2.1, hwB]
  have hlin : ∀ i, HasDerivAt (fun s : ℂ => w i + s * v i) (v i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (v i)).const_add (w i)
  have hlow : ∀ q : LowIdx Ψ N j, v (ε (Sum.inr (Sum.inl q))) = 0 := fun q => by
    have hrel : ∀ s : ℂ, lowRead M F (bl (wB ε w)) h (fstPt k₀ (wPhi M F bl h ε k₀ τ ca cb (w + s • v)))
        q.1.1 q.1.2.1 q.1.2.2 = w (ε (Sum.inr (Sum.inl q))) + s * v (ε (Sum.inr (Sum.inl q))) := fun s => by
      have := congrFun (hR _ (hmem s)).2 (ε (Sum.inr (Sum.inl q)))
      simp only [wRho, Equiv.symm_apply_apply] at this
      rw [hbase s] at this
      simpa using this
    cases hk : M.blk (q.1.1, stepOf N j q.1.2.2) with
    | none =>
      have e0 := hrel 0
      have e1 := hrel 1
      rw [lowRead_none M F _ h _ _ hk] at e0 e1
      simp only [zero_mul, add_zero, one_mul] at e0 e1
      rw [← e0, zero_add] at e1
      exact e1.symm
    | some k =>
      have h1 := fst_deriv M F (bl (wB ε w)) h (Z := fun s : ℂ => wPhi M F bl h ε k₀ τ ca cb (w + s • v)) hdZ hcZ hp0
        (τ' := q.1.1) (b' := q.1.2.2) q.1.2.1 hk (hfst (q.1.1, stepOf N j q.1.2.2) k hk)
      rw [funext hrel] at h1
      exact (hlin _).unique h1
  have hst : stepOf N j ca = a := stepOf_lastCol M.j_le hc.2.2.2.1
  have hk₀ : M.blk (τ, stepOf N j ca) = some k₀ := by
    rw [hst]
    exact hc.2.2.1
  have ht : v (ε (Sum.inr (Sum.inr ()))) = 0 := by
    have hrel : ∀ s : ℂ, lowRead M F (bl (wB ε w)) h (sndPt k₀ (wPhi M F bl h ε k₀ τ ca cb (w + s • v))) τ cb ca -
        lowRead M F (bl (wB ε w)) h (fstPt k₀ (wPhi M F bl h ε k₀ τ ca cb (w + s • v))) τ cb ca =
        w (ε (Sum.inr (Sum.inr ()))) + s * v (ε (Sum.inr (Sum.inr ()))) := fun s => by
      have := congrFun (hR _ (hmem s)).2 (ε (Sum.inr (Sum.inr ())))
      simp only [wRho, Equiv.symm_apply_apply] at this
      rw [hbase s] at this
      simpa using this
    have h1 := snd_deriv M F (bl (wB ε w)) h (Z := fun s : ℂ => wPhi M F bl h ε k₀ τ ca cb (w + s • v)) hdZ hcZ hp0
      (τ' := τ) (b' := ca) cb hk₀ (by rw [hst]; exact hsnd)
    have h2 := fst_deriv M F (bl (wB ε w)) h (Z := fun s : ℂ => wPhi M F bl h ε k₀ τ ca cb (w + s • v)) hdZ hcZ hp0
      (τ' := τ) (b' := ca) cb hk₀ (hfst (τ, stepOf N j ca) k₀ hk₀)
    have h3 := h1.fun_sub h2
    rw [funext hrel, sub_zero] at h3
    exact (hlin _).unique h3
  funext i
  obtain ⟨x, rfl⟩ := ε.surjective i
  rcases x with l | q | u
  · exact congrFun hb0 l
  · exact hlow q
  · exact ht
end GlobalTheory.CompanionTheory.Ar.PB.WMan.Imm
