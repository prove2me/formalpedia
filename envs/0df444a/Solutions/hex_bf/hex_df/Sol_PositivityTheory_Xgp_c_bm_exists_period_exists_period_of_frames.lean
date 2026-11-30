-- Prove2me | solution 1 for PositivityTheory.Xgp.c_bm_exists_period.exists_period_of_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:49:57.505472+00:00
-- url     : https://prove2.me/submissions/7e4a1151-c10b-402a-a1de-477274bcfa19

import Mathlib
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
import Definitions.hex_7c.hex_69.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ExistsPeriodMatrix
import Definitions.hex_5b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsContraction
import Definitions.hex_d7.hex_a3.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ExistsPeriodOfFrames
import Theorems.hex_56.hex_b2.Thm_PositivityTheory_Xgp_c_bm_exists_period_Pr_map
import Theorems.hex_1f.hex_79.Thm_PositivityTheory_Xgp_c_bm_exists_period_Pr_mul_self
import Theorems.hex_fd.hex_6e.Thm_PositivityTheory_Xgp_c_bm_exists_period_Pr_mul_ne
import Theorems.hex_a1.hex_4a.Thm_PositivityTheory_Xgp_c_bm_exists_period_exists_coord
import Theorems.hex_2e.hex_1f.Thm_PositivityTheory_Xgp_c_bm_exists_period_form_const
import Theorems.hex_fd.hex_8a.Thm_PositivityTheory_Xgp_c_bm_exists_period_exists_cols
import Theorems.hex_f9.hex_e4.Thm_PositivityTheory_Xgp_c_bm_exists_period_herm_eq
import Theorems.hex_16.hex_2c.Thm_PositivityTheory_Xgp_c_bm_exists_period_posDef_K
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_Flat_TrivRed_mono
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_85.hex_47.Thm_GlobalTheory_CompanionTheory_Ar_PB_omEmb_strictMono
import Theorems.hex_03.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_PB_wEmb_strictMono
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_a2.hex_27.Thm_GlobalTheory_PeriodChart_conj_rt
import Theorems.hex_1a.hex_36.Thm_GlobalTheory_PeriodChart_isHermitian_iff
import Theorems.hex_8f.hex_38.Thm_GlobalTheory_PeriodChart_sesq_apply
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_dc.hex_46.Thm_PositivityTheory_Xgp_c_bm_exists_period_HolM_const
import Theorems.hex_23.hex_03.Thm_PositivityTheory_Xgp_c_bm_exists_period_HolM_mono
import Theorems.hex_42.hex_74.Thm_PositivityTheory_Xgp_c_bm_exists_period_dM_const
import Theorems.hex_84.hex_c5.Thm_PositivityTheory_Xgp_c_bm_exists_period_dM_mul
import Theorems.hex_c0.hex_59.Thm_PositivityTheory_Xgp_c_bm_exists_period_exists_periodMatrix
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BMx ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped ComplexOrder
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_period
open GlobalTheory.PeriodChart
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {g : ℕ}
namespace PositivityTheory.Xgp.c_bm_exists_period
theorem _root_.solution {D : Datum H} {p q n : ℕ} {ty : Fin g → (E →+* ℂ)} (hty : IsTypeFn H p q ty)
    {B : Set (Fin n → ℂ)} (hB : IsOpen B) {u₀ : Fin n → ℂ} (hu₀ : u₀ ∈ B)
    {P : (Fin n → ℂ) → (D.La →+ (Fin g → ℂ))} (hP : IsHolPeriods D ty B P) {s : E →+* ℂ}
    (hs : s (H.rt : E) = H.rt0) {W : Fin (p + q) → (Fin n → ℂ) → Fin g → ℂ} (hW : ∀ k, DifferentiableOn ℂ (W k) B)
    (hWo : ∀ u ∈ B, ∀ a i, ty i ≠ ComplexEmbedding.conjugate s → W (omEmb p q a) u i = 0)
    (hWw : ∀ u ∈ B, ∀ a i, ty i ≠ s → W (wEmb p q a) u i = 0) {G : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ}
    (hG : ∀ u ∈ B, (G u).IsHermitian ∧ (∀ z : Fin g → ℂ, z ≠ 0 → 0 < (hermForm (G u) z z).re) ∧
      ∀ x y, (hermForm (G u) (P u x) (P u y)).im = D.EF x y)
    {Γ : (Fin n → ℂ) → Matrix (Fin (p + q)) (Fin (p + q)) ℂ}
    (hΓ : ∀ u ∈ B, Γ u = Matrix.of fun i j => (Real.pi : ℂ) * hermForm (G u) (W j u) (W i u)) (h0 : (Γ u₀).PosDef) :
    ∃ (B' : Set (Fin n → ℂ)) (Pi : (Fin n → ℂ) → Matrix (Fin (p + q)) (Fin (p + q)) ℂ), IsOpen B' ∧ u₀ ∈ B' ∧
      B' ⊆ B ∧ HolM B' Pi ∧ (∀ u ∈ B', IsPeriodGram p (Pi u) (blockG (Γ u))) ∧
      ∀ v, (∀ a b : Fin (p + q), p + q - p ≤ (a : ℕ) → (b : ℕ) < p + q - p → ((Pi u₀)⁻¹ * dM Pi u₀ v) a b = 0) →
        ∀ α β : Matrix (Fin g) (Fin g) ℂ,
          (∀ x, fderiv ℂ (fun u => P u x) u₀ v = α *ᵥ P u₀ x + β *ᵥ star (P u₀ x)) →
          (∀ i k, ty i ≠ ty k → α i k = 0) → (∀ i k, ty i ≠ ComplexEmbedding.conjugate (ty k) → β i k = 0) →
          ∀ i k, ty i = s → β i k = 0 := by
  classical
  set s' := ComplexEmbedding.conjugate s with hs'
  have hs'0 : s' (H.rt : E) ≠ H.rt0 := (conj_rt H s).1 hs
  have hne : s ≠ s' := fun h => hs'0 (h ▸ hs)
  let Wo : (Fin n → ℂ) → Matrix (Fin g) (Fin q) ℂ := fun u => Matrix.of fun i a => W (omEmb p q a) u i
  let Ww : (Fin n → ℂ) → Matrix (Fin g) (Fin p) ℂ := fun u => Matrix.of fun i a => W (wEmb p q a) u i
  let K : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ := fun u => (Real.pi : ℂ) • (G u)ᵀ
  have hK : ∀ u ∈ B, (K u).PosDef := fun u hu => posDef_K (hG u hu).1 (hG u hu).2.1
  have eo : ∀ u ∈ B, omBlock (Γ u) = (Wo u)ᴴ * K u * Wo u := fun u hu => by
    ext a b; rw [herm_eq, hΓ u hu]; rfl
  have ew : ∀ u ∈ B, wBlock (Γ u) = (Ww u)ᴴ * K u * Ww u := fun u hu => by
    ext a b; rw [herm_eq, hΓ u hu]; rfl
  have inj : ∀ {r : ℕ} (V : Matrix (Fin g) (Fin r) ℂ), (Vᴴ * K u₀ * V).PosDef → ∀ c, V *ᵥ c = 0 → c = 0 := by
    intro r V h c hc
    by_contra h1
    have := h.dotProduct_mulVec_pos h1
    rw [← Matrix.mulVec_mulVec, hc] at this
    simp at this
  obtain ⟨B₁, Lo, hB₁, h₁, s₁, hLo, eLo⟩ := exists_coord (W := Wo) ((hty s').2 hs'0) hB hu₀
    (fun i a => differentiableOn_pi.1 (hW _) i) (fun u hu i a h => hWo u hu a i h)
    (inj _ (eo u₀ hu₀ ▸ h0.submatrix (omEmb_strictMono p q).injective))
  obtain ⟨B₂, Lw, hB₂, h₂, s₂, hLw, eLw⟩ := exists_coord (W := Ww) ((hty s).1 hs) hB hu₀
    (fun i a => differentiableOn_pi.1 (hW _) i) (fun u hu i a h => hWw u hu a i h)
    (inj _ (ew u₀ hu₀ ▸ h0.submatrix (wEmb_strictMono p q).injective))
  have LoP : ∀ u ∈ B₁, Lo u * Pr ty s' = Lo u := fun u hu => by
    rw [← (eLo u hu).2, ← Matrix.mul_assoc, (eLo u hu).1, Matrix.one_mul]
  have LwP : ∀ u ∈ B₂, Lw u * Pr ty s = Lw u := fun u hu => by
    rw [← (eLw u hu).2, ← Matrix.mul_assoc, (eLw u hu).1, Matrix.one_mul]
  have PWo : Pr ty s' * Wo u₀ = Wo u₀ := by rw [← (eLo u₀ h₁).2, Matrix.mul_assoc, (eLo u₀ h₁).1, Matrix.mul_one]
  have PWw : Pr ty s * Ww u₀ = Ww u₀ := by rw [← (eLw u₀ h₂).2, Matrix.mul_assoc, (eLw u₀ h₂).1, Matrix.mul_one]
  have LwWo : Lw u₀ * Wo u₀ = 0 := by
    rw [← LwP u₀ h₂, ← PWo, Matrix.mul_assoc, ← Matrix.mul_assoc (Pr ty s), Pr_mul_ne ty hne]; simp
  have LoWw : Lo u₀ * Ww u₀ = 0 := by
    rw [← LoP u₀ h₁, ← PWw, Matrix.mul_assoc, ← Matrix.mul_assoc (Pr ty s'), Pr_mul_ne ty hne.symm]; simp
  let m : (Fin g → ℂ) → Fin q ⊕ Fin p → ℂ := fun z => Sum.elim (star (Lo u₀ *ᵥ z)) (Lw u₀ *ᵥ z)
  have hspan : Submodule.span ℂ (Set.range fun x => m (P u₀ x)) = ⊤ := by
    have hall : ∀ z, m z ∈ Submodule.span ℂ (Set.range fun x => m (P u₀ x)) := fun z => by
      have hz : z ∈ Submodule.span ℝ (Set.range (P u₀)) := (hP.1 u₀ hu₀).2.2.2.1 ▸ Submodule.mem_top
      induction hz using Submodule.span_induction with
      | mem x hx => obtain ⟨a, rfl⟩ := hx; exact Submodule.subset_span ⟨a, rfl⟩
      | zero => convert Submodule.zero_mem _; ext (a | a) <;> simp [m]
      | add x y _ _ hx hy =>
        convert Submodule.add_mem _ hx hy using 1; ext (a | a) <;> simp [m, Matrix.mulVec_add]
      | smul r x _ hx =>
        convert Submodule.smul_mem _ (r : ℂ) hx using 1; ext (a | a) <;> simp [m, Matrix.mulVec_smul]
    rw [eq_top_iff, ← (Pi.basisFun ℂ (Fin q ⊕ Fin p)).span_eq, Submodule.span_le]
    rintro _ ⟨a | a, rfl⟩
    · suffices e : Pi.basisFun ℂ (Fin q ⊕ Fin p) (.inl a) = m (Wo u₀ *ᵥ Pi.single a 1) by
        rw [e]; exact hall _
      ext (b | b) <;> simp [m, Matrix.mulVec_mulVec, (eLo u₀ h₁).1, LwWo, Pi.single_apply, apply_ite,
        -Matrix.mulVec_single]
    · suffices e : Pi.basisFun ℂ (Fin q ⊕ Fin p) (.inr a) = m (Ww u₀ *ᵥ Pi.single a 1) by
        rw [e]; exact hall _
      ext (b | b) <;> simp [m, Matrix.mulVec_mulVec, (eLw u₀ h₂).1, LoWw, Pi.single_apply, -Matrix.mulVec_single]
  obtain ⟨lam, hlam⟩ := exists_cols _ hspan
  let Λ : (Fin n → ℂ) → Matrix (Fin g) (Fin q ⊕ Fin p) ℂ := fun u => Matrix.of fun i j => P u (lam j) i
  have hΛ : HolM B Λ := fun i j => differentiableOn_pi.1 (hP.2 (lam j)) i
  have h12 : u₀ ∈ B₁ ∩ B₂ := ⟨h₁, h₂⟩
  have pd : ∀ {r : ℕ} (V : Matrix (Fin g) (Fin r) ℂ) (L : Matrix (Fin r) (Fin g) ℂ), L * V = 1 → ∀ u ∈ B,
      (Vᴴ * K u * V).PosDef := fun V L h u hu => (hK u hu).conjTranspose_mul_mul_same fun c c' e => by
    have := congrArg (L *ᵥ ·) e
    simpa [Matrix.mulVec_mulVec, h] using this
  have hform : ∀ u ∈ B₁ ∩ B₂, ∀ j k, ((Lw u * Λ u)ᴴ * wBlock (Γ u) * (Lw u * Λ u) -
      ((Lo u * Λ u)ᴴ * omBlock (Γ u) * (Lo u * Λ u))ᵀ) j k = Real.pi *
      (hermForm (G u) (Pr ty s *ᵥ P u (lam k)) (Pr ty s *ᵥ P u (lam j)) - starRingEnd ℂ (hermForm (G u)
        (Pr ty s' *ᵥ P u (lam k)) (Pr ty s' *ᵥ P u (lam j)))) := fun u hu j k => by
    have e1 : (Lw u * Λ u)ᴴ * wBlock (Γ u) * (Lw u * Λ u) = (Pr ty s * Λ u)ᴴ * K u * (Pr ty s * Λ u) := by
      rw [ew u (s₁ hu.1), ← (eLw u hu.2).2]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have e2 : (Lo u * Λ u)ᴴ * omBlock (Γ u) * (Lo u * Λ u) = (Pr ty s' * Λ u)ᴴ * K u * (Pr ty s' * Λ u) := by
      rw [eo u (s₁ hu.1), ← (eLo u hu.1).2]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [e1, e2, Matrix.sub_apply, Matrix.transpose_apply, herm_eq, herm_eq, mul_sub,
      ← sesq_apply (G u) (Pr ty s' *ᵥ P u (lam k)), ← (isHermitian_iff _).1 (hG u (s₁ hu.1)).1]
    rfl
  obtain ⟨B', Pi, hB', hu', hsub, hPi, hgr, hder⟩ := exists_periodMatrix (hB₁.inter hB₂) h12
    (A := fun u => Lw u * Λ u) (Bm := fun u => Lo u * Λ u)
    ((hLw.mono Set.inter_subset_right).mul (hΛ.mono fun _ h => s₁ h.1))
    ((hLo.mono Set.inter_subset_left).mul (hΛ.mono fun _ h => s₁ h.1))
    (Go := fun u => omBlock (Γ u)) (Gw := fun u => wBlock (Γ u))
    (fun u hu => by rw [eo u (s₁ hu.1)]; exact pd _ _ (eLo u hu.1).1 u (s₁ hu.1))
    (fun u hu => by rw [ew u (s₁ hu.1)]; exact pd _ _ (eLw u hu.2).1 u (s₁ hu.1))
    (Ψ := (Lw u₀ * Λ u₀)ᴴ * wBlock (Γ u₀) * (Lw u₀ * Λ u₀) - ((Lo u₀ * Λ u₀)ᴴ * omBlock (Γ u₀) * (Lo u₀ * Λ u₀))ᵀ)
    (fun u hu => by
      ext j k
      rw [hform u hu, hform u₀ h12, form_const (hP.1 u₀ hu₀) (hP.1 u (s₁ hu.1)) (hG u₀ hu₀).2.2 (hG u (s₁ hu.1)).2.2])
    (by
      convert hlam using 2
      ext (a | a) j <;> rfl)
  refine ⟨B', Pi, hB', hu', fun _ h => s₁ (hsub h).1, hPi, hgr, fun v hv α β hd hα hβ => ?_⟩
  have hn : B₂ ∈ nhds u₀ := hB₂.mem_nhds h₂
  have dΛ : dM Λ u₀ v = α * Λ u₀ + β * (Λ u₀).map (starRingEnd ℂ) := by
    ext i j
    have h1 := congrFun (hd (lam j)) i
    have h2 := fderiv_pi (𝕜 := ℂ) (φ := fun i u => P u (lam j) i) (x := u₀)
      (fun i => (hΛ i j).differentiableAt (hB.mem_nhds hu₀))
    have h3 : fderiv ℂ (fun u => P u (lam j)) u₀ v i = fderiv ℂ (fun u => P u (lam j) i) u₀ v := by
      rw [show (fun u => P u (lam j)) = fun u i => P u (lam j) i from rfl, h2]; rfl
    exact h3.symm.trans h1
  have dL : dM Lw u₀ v = dM Lw u₀ v * Pr ty s := by
    have h1 := dM_mul hLw (HolM.const B₂ (Pr ty s)) hn v
    rw [dM_const (A := fun _ => Pr ty s) (.of_forall fun _ => rfl), Matrix.mul_zero, add_zero] at h1
    rw [← h1]
    ext a b
    have : (fun u => Lw u a b) =ᶠ[nhds u₀] fun u => (Lw u * Pr ty s) a b :=
      Filter.eventually_of_mem hn fun u hu => by simp only [LwP u hu]
    simp only [dM, Matrix.of_apply, this.fderiv_eq]
  have cα : Pr ty s * α = α * Pr ty s := by
    ext i k
    rw [Pr, diagonal_mul, mul_diagonal]
    by_cases h : ty i = ty k
    · rw [h, mul_comm]
    · simp [hα i k h]
  have cβ : Pr ty s * β = β * Pr ty s' := by
    ext i k
    rw [Pr, Pr, diagonal_mul, mul_diagonal]
    by_cases h : ty i = ComplexEmbedding.conjugate (ty k)
    · have : ty i = s ↔ ty k = s' := by
        rw [h, hs']
        exact ⟨fun e => by rw [← e, ComplexEmbedding.involutive_conjugate E], fun e => by
          rw [e, ComplexEmbedding.involutive_conjugate E]⟩
      simp only [this, mul_comm]
    · simp [hβ i k h]
  have PC : (Wo u₀).map (starRingEnd ℂ) * (Lo u₀).map (starRingEnd ℂ) = Pr ty s' := by
    rw [← Matrix.map_mul, (eLo u₀ h₁).2, Pr_map]
  have hz := hder v hv ((dM Lw u₀ v + Lw u₀ * α) * Ww u₀) (Lw u₀ * β * (Wo u₀).map (starRingEnd ℂ)) (by
    rw [dM_mul hLw (hΛ.mono s₂) hn, dΛ, Matrix.map_mul]
    have a1 : (dM Lw u₀ v + Lw u₀ * α) * Ww u₀ * (Lw u₀ * Λ u₀) = dM Lw u₀ v * Λ u₀ + Lw u₀ * (α * Λ u₀) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Ww u₀), (eLw u₀ h₂).2, ← Matrix.mul_assoc, Matrix.add_mul, ← dL,
        Matrix.mul_assoc (Lw u₀), ← cα, ← Matrix.mul_assoc (Lw u₀), LwP u₀ h₂, Matrix.add_mul, Matrix.mul_assoc]
    have a2 : Lw u₀ * β * (Wo u₀).map (starRingEnd ℂ) * ((Lo u₀).map (starRingEnd ℂ) * (Λ u₀).map (starRingEnd ℂ)) =
        Lw u₀ * (β * (Λ u₀).map (starRingEnd ℂ)) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((Wo u₀).map _), PC, ← Matrix.mul_assoc, Matrix.mul_assoc (Lw u₀) β,
        ← cβ, ← Matrix.mul_assoc (Lw u₀), LwP u₀ h₂, Matrix.mul_assoc]
    rw [a1, a2, Matrix.mul_add, add_assoc])
  have hz' : Pr ty s * β = 0 := by
    have : Ww u₀ * (Lw u₀ * β * (Wo u₀).map (starRingEnd ℂ)) * (Lo u₀).map (starRingEnd ℂ) = Pr ty s * β := by
      rw [Matrix.mul_assoc (Ww u₀), Matrix.mul_assoc (Lw u₀ * β), PC, Matrix.mul_assoc (Lw u₀), ← cβ,
        ← Matrix.mul_assoc, (eLw u₀ h₂).2, ← Matrix.mul_assoc, Pr_mul_self]
    rw [← this, hz]; simp
  intro i k hi
  have := congrFun (congrFun hz' i) k
  simpa [Pr, diagonal_mul, hi] using this
end PositivityTheory.Xgp.c_bm_exists_period
