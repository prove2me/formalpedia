-- Prove2me | solution 1 for UpperTheory.Esk.diagonal_terms_contribution_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:31:42.249252+00:00
-- url     : https://prove2.me/submissions/2fd8c4f0-f6e9-4273-9f5e-f94a14f72a4b

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_12.hex_94.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DiagonalTermsContributionProof
import Theorems.hex_49.hex_64.Thm_UpperTheory_Esk_DiagonalTermsContribution_comm_diag
import Theorems.hex_96.hex_56.Thm_UpperTheory_Esk_DiagonalTermsContribution_diagz
import Theorems.hex_4f.hex_aa.Thm_UpperTheory_Esk_DiagonalTermsContribution_equiv_f
import Theorems.hex_22.hex_56.Thm_UpperTheory_Esk_DiagonalTermsContribution_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory.Esk.DiagonalTermsContribution
namespace UpperTheory.Esk
theorem _root_.solution : UpperTheory.Esk.B1a → UpperTheory.Esk.B1b → UpperTheory.Esk.UpperHalfPlaneMeasureCoordinates → UpperTheory.Esk.DiagonalIntegrandVanishes → UpperTheory.Esk.C1 → UpperTheory.Esk.E0a → UpperTheory.Esk.KernelTermsInvariantBounded → UpperTheory.Esk.Ecut → UpperTheory.Esk.Fcen → UpperTheory.Esk.F2 := by
  classical
  intro hB1a hB1b hB5a hB5b hC1 hE0a hE0c hEcut hFcen
  intro F I Gf ι _ _ _ _ D k a hyp γ ω hTE β hβ hint
  obtain ⟨hcount, -, hpres, -, -, -, -, -⟩ := hE0a F I Gf D hyp.ax
  obtain ⟨-, hconj, hmeas, -, hsupp, hreg⟩ := hE0c F I Gf ι D k a hyp
  obtain ⟨hsfP, -, hB1g⟩ := hB1a
  haveI := hsfP
  haveI : Countable (PG F) := hcount
  have hu : ∀ z : D.Xs, D.kk k a γ (ω, z) = D.Te a γ.out (D.rep ω) *
      ∏ i, (q1 (k i) ((z : X I) i) (D.r i γ.out • (z : X I) i) * j1 (k i) (D.r i γ.out) ((z : X I) i)) := by
    intro z
    show D.Te a γ.out (D.rep ω) * (qq k z (D.act γ.out z) * D.J k γ.out z) = _
    unfold qq Dat.J
    rw [← Finset.prod_mul_distrib]; rfl
  by_cases hT : D.Te a γ.out (D.rep ω) = 0
  · simp [hu, hT]
  obtain ⟨i0, hi0⟩ := hsupp γ ω hT
  obtain ⟨htr, htr2⟩ := hreg γ ω i0 hi0
  have rapp : ∀ v (δ : GL (Fin 2) F) (i j : Fin 2), (D.r v δ : Matrix (Fin 2) (Fin 2) ℝ) i j = D.σ v ((δ : Matrix (Fin 2) (Fin 2) F) i j) :=
    fun _ _ _ _ => rfl
  obtain ⟨v, hv⟩ : ∃ v, 4 * (D.r v γ.out : Matrix (Fin 2) (Fin 2) ℝ).det < (D.r v γ.out : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 := by
    unfold Dat.TotEll at hTE
    push_neg at hTE
    obtain ⟨v, hv⟩ := hTE
    refine ⟨v, ?_⟩
    have e1 : (D.r v γ.out : Matrix (Fin 2) (Fin 2) ℝ).det = D.σ v (γ.out : Matrix (Fin 2) (Fin 2) F).det := by
      rw [Matrix.det_fin_two, Matrix.det_fin_two, rapp, rapp, rapp, rapp]; simp
    have e2 : (D.r v γ.out : Matrix (Fin 2) (Fin 2) ℝ).trace = D.σ v (γ.out : Matrix (Fin 2) (Fin 2) F).trace := by
      rw [Matrix.trace_fin_two, Matrix.trace_fin_two, rapp, rapp]; simp
    rw [e1, e2]
    refine lt_of_le_of_ne hv fun h => htr2 ((D.σ v).injective ?_).symm
    rw [map_mul, map_pow, map_ofNat]; exact h
  obtain ⟨g0, h01, h10, hne⟩ := diagz _ hv
  obtain ⟨φ, -, hφeq, -, -, hφ0, -⟩ := hB5b (k v) (hyp.four v) (g0⁻¹ * D.r v γ.out * g0) h01 h10 hne
  obtain ⟨-, hcutS⟩ := hEcut F I Gf D hyp.ax
  have hSmem : ∀ δ : PG F, δ ∈ MulAction.stabilizer (PG F) ((γ, ω) : D.Cj × D.Om) → δ * γ * δ⁻¹ = γ ∧ δ • ω = ω := by
    intro δ hδ
    have h := (MulAction.mem_stabilizer_iff).1 hδ
    exact ⟨congrArg (fun p : D.Cj × D.Om => D.el p.1) h, congrArg Prod.snd h⟩
  set S := MulAction.stabilizer (PG F) ((γ, ω) : D.Cj × D.Om) with hS
  obtain ⟨β0, hβ0⟩ := hcutS ω (MulAction.stabilizer (PG F) ((γ, ω) : D.Cj × D.Om)) fun δ hδ => (hSmem δ hδ).2
  have hcomm : ∀ δ : PG F, δ ∈ MulAction.stabilizer (PG F) ((γ, ω) : D.Cj × D.Om) →
      D.r v δ.out * D.r v γ.out = D.r v γ.out * D.r v δ.out := by
    intro δ hδ
    have h1 := (hSmem δ hδ).1
    have h2 : ((δ.out : GL (Fin 2) F) : PG F) * (γ.out : PG F) * ((δ.out : GL (Fin 2) F) : PG F)⁻¹ = (γ.out : PG F) := by
      simpa only [QuotientGroup.out_eq'] using h1
    rw [← map_mul, hFcen F γ.out δ.out htr h2, map_mul]
  have hdiag : ∀ δ : PG F, δ ∈ MulAction.stabilizer (PG F) ((γ, ω) : D.Cj × D.Om) →
      (g0⁻¹ * D.r v δ.out * g0) 0 1 = 0 ∧ (g0⁻¹ * D.r v δ.out * g0) 1 0 = 0 := by
    intro δ hδ
    apply comm_diag _ _ h01 h10 hne
    simp only [mul_assoc, mul_inv_cancel_left]
    rw [← mul_assoc (D.r v δ.out) (D.r v γ.out) g0, hcomm δ hδ, mul_assoc]
  have hact : ∀ (δ : PG F) (z : D.Xs) (i : I), (δ • z : X I) i = D.r i δ.out • (z : X I) i := by
    intro δ z i
    conv_lhs => rw [← QuotientGroup.out_eq' δ]
    rfl
  have hsm : ∀ h : GL (Fin 2) ℝ, Continuous (fun w : P => h • w) := fun h => (hB1g h).1
  have hyco : Continuous (yco g0) :=
    Continuous.subtype_mk (Complex.continuous_im.comp (continuous_subtype_val.comp (hsm g0⁻¹))) _
  have hfpr : Continuous (fpr g0) := (hsm g0).comp (hB5a.2.2.comp (continuous_const.prodMk hyco))
  have hpm : Measurable (proj g0 v : X I → X I) := (continuous_id.update v (hfpr.comp (continuous_apply v))).measurable
  have hactS : ∀ (δ : S) (z : D.Xs) (i : I), (δ • z : X I) i = D.r i (δ : PG F).out • (z : X I) i :=
    fun δ z i => hact δ z i
  have hpeq : ∀ (δ : S) (z : D.Xs) (i : I), proj g0 v (δ • z) i = D.r i (δ : PG F).out • proj g0 v z i := by
    intro δ z i
    by_cases hi : i = v
    · rw [hi]
      have l1 : proj g0 v (δ • z) v = fpr g0 ((δ • z : X I) v) := Function.update_self _ _ _
      have l2 : proj g0 v z v = fpr g0 ((z : X I) v) := Function.update_self _ _ _
      rw [l1, l2, hactS δ z v]
      exact equiv_f g0 _ (hdiag δ δ.2).1 (hdiag δ δ.2).2 _
    · have l1 : proj g0 v (δ • z) i = (δ • z : X I) i := Function.update_of_ne hi _ _
      have l2 : proj g0 v z i = (z : X I) i := Function.update_of_ne hi _ _
      rw [l1, l2]
      exact hactS δ z i
  have hβ' : IsCut (MulAction.stabilizer (PG F) ((γ, ω) : D.Cj × D.Om)) (fun z : D.Xs => β0 (proj g0 v z)) := by
    refine ⟨hβ0.meas.comp hpm, fun z => hβ0.nonneg _, fun z => ?_⟩
    have hfun : (fun δ : S => β0 (proj g0 v (δ • z))) = fun δ : S => β0 (δ • (show D.Xs from proj g0 v z)) :=
      funext fun δ => congrArg β0 (funext fun i => (hpeq δ z i).trans (hactS δ (proj g0 v z) i).symm)
    show HasSum (fun δ : S => β0 (proj g0 v (δ • z))) 1
    rw [hfun]
    exact hβ0.sum _
  have hpresS : Pres (MulAction.stabilizer (PG F) ((γ, ω) : D.Cj × D.Om)) (volume : Measure D.Xs) :=
    fun δ => hpres (δ : PG F)
  have hum : Measurable (fun z : D.Xs => D.kk k a γ (ω, z)) := (hmeas γ).comp (measurable_const.prodMk measurable_id)
  have hinv : ∀ (δ : MulAction.stabilizer (PG F) ((γ, ω) : D.Cj × D.Om)) (z : D.Xs),
      D.kk k a γ (ω, δ • z) = D.kk k a γ (ω, z) := by
    intro δ z
    obtain ⟨h1, h2⟩ := hSmem δ δ.2
    have := hconj δ γ (ω, z)
    rw [h1] at this
    rw [← this, Prod.smul_mk, h2]
    rfl
  obtain ⟨hint', heq⟩ := (hC1 (MulAction.stabilizer (PG F) ((γ, ω) : D.Cj × D.Om)) D.Xs volume hpresS β
    (fun z : D.Xs => β0 (proj g0 v z)) hβ hβ').2 (fun z : D.Xs => D.kk k a γ (ω, z)) hum hinv hint
  refine heq.trans ?_
  let fac : I → P → ℂ := fun i w => q1 (k i) w (D.r i γ.out • w) * j1 (k i) (D.r i γ.out) w
  have hint'' : Integrable (fun z : D.Xs => β0 (proj g0 v z) • (D.Te a γ.out (D.rep ω) * ∏ i, fac i (z i))) := by
    refine hint'.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [hu]; rfl
  have e3 : ∫ z : D.Xs, β0 (proj g0 v z) • D.kk k a γ (ω, z) =
      ∫ z : X I, β0 (proj g0 v z) • (D.Te a γ.out (D.rep ω) * ∏ i, fac i (z i)) := by
    congr 1; funext z; rw [hu z]
  have hmeasg : ∀ h : GL (Fin 2) ℝ, Measurable (fun w : P => h • w) := fun h => (hsm h).measurable
  let E : ℝ × {y : ℝ // y ≠ 0} ≃ᵐ P := (ptE hB5a.2.2).trans (smulE g0 (hmeasg g0) (hmeasg g0⁻¹))
  have hEapp : ∀ x y (hy : y ≠ 0), E (x, ⟨y, hy⟩) = g0 • pt x y hy := fun _ _ _ => rfl
  have hE : MeasurePreserving E _ volume := (hB1g g0).2.comp hB5a.1
  have hfE : ∀ x y, fpr g0 (E (x, y)) = E (0, y) := by
    rintro x ⟨y, hy⟩
    have hy' : (yco g0 (E (x, ⟨y, hy⟩))).1 = y := by
      show (g0⁻¹ • E (x, ⟨y, hy⟩)).1.im = y
      rw [hEapp, inv_smul_smul]
      simp [pt]
    rw [fpr, hEapp 0 y hy]
    congr 1
    apply Subtype.ext
    show ((yco g0 (E (x, ⟨y, hy⟩))).1 : ℂ) * (((0 : ℝ) : ℂ) + Complex.I) = (y : ℂ) * (((0 : ℝ) : ℂ) + Complex.I)
    rw [hy']
  obtain ⟨hcoc, hjne, hq, -⟩ := hB1b
  have hs0 : IsOpen {y : ℝ | y ≠ 0} := isOpen_compl_singleton
  haveI : LocallyCompactSpace {y : ℝ // y ≠ 0} := hs0.locallyCompactSpace
  haveI : IsFiniteMeasureOnCompacts (Measure.comap (Subtype.val : {y : ℝ // y ≠ 0} → ℝ) volume) :=
    .comap' _ continuous_subtype_val (MeasurableEmbedding.subtype_coe hs0.measurableSet)
  have hfac : ∀ x y, fac v (E (x, y)) = φ x := by
    rintro x ⟨y, hy⟩
    rw [← hφeq x y hy, hEapp]
    show q1 (k v) (g0 • pt x y hy) (D.r v γ.out • g0 • pt x y hy) * j1 (k v) (D.r v γ.out) (g0 • pt x y hy) = _
    have hgd : D.r v γ.out * g0 = g0 * (g0⁻¹ * D.r v γ.out * g0) := by group
    have e1 : D.r v γ.out • g0 • pt x y hy = g0 • (g0⁻¹ * D.r v γ.out * g0) • pt x y hy := by
      rw [smul_smul, smul_smul, hgd]
    rw [e1]
    have A := hcoc (k v) (D.r v γ.out) g0 (pt x y hy)
    rw [hgd] at A
    have B := hcoc (k v) g0 (g0⁻¹ * D.r v γ.out * g0) (pt x y hy)
    have C := hq (k v) g0 (pt x y hy) ((g0⁻¹ * D.r v γ.out * g0) • pt x y hy)
    apply mul_right_cancel₀ (hjne (k v) g0 (pt x y hy))
    linear_combination (-(q1 (k v) (g0 • pt x y hy) (g0 • (g0⁻¹ * D.r v γ.out * g0) • pt x y hy))) * A +
      q1 (k v) (g0 • pt x y hy) (g0 • (g0⁻¹ * D.r v γ.out * g0) • pt x y hy) * B +
      j1 (k v) (g0⁻¹ * D.r v γ.out * g0) (pt x y hy) * C
  have hb : ∀ (z : X I) x y, β0 (proj g0 v (Function.update z v (E (x, y)))) =
      β0 (proj g0 v (Function.update z v (E (0, y)))) := by
    intro z x y
    simp only [proj, Function.update_idem, Function.update_self, hfE]
  rw [e3]
  exact core v E hE φ hφ0 fac hfac _ (fun z => β0 (proj g0 v z)) hb hint''
end UpperTheory.Esk
