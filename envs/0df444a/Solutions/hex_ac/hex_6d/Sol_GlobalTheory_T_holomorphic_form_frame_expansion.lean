-- Prove2me | solution 1 for GlobalTheory.T.holomorphic_form_frame_expansion
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:16:34.958798+00:00
-- url     : https://prove2.me/submissions/30ede85e-6649-4c85-aeec-eb733d2cde66

import Mathlib
import Definitions.hex_b6.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicFormFrameExpansion
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_60.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicFormFrameExpansionStatement
import Theorems.hex_94.hex_26.Thm_Formalism_IndefR_FWT_archM_eq
import Theorems.hex_37.hex_96.Thm_GlobalTheory_FockCompare_RealAction_infMat_mem_UH
import Theorems.hex_5d.hex_c0.Thm_GlobalTheory_HolRead_AdExt_archM_eq
import Theorems.hex_78.hex_68.Thm_GlobalTheory_HolRead_AdExt_conjAt_unitLie
import Theorems.hex_13.hex_6b.Thm_GlobalTheory_HolRead_AdExt_exists_torus
import Theorems.hex_1a.hex_e5.Thm_GlobalTheory_HolRead_AdExt_fderiv_atPlace
import Theorems.hex_c9.hex_e7.Thm_GlobalTheory_HolRead_AdExt_isUnit_det_of_sign
import Theorems.hex_7c.hex_e8.Thm_GlobalTheory_HolRead_AdExt_mat_unitFr
import Theorems.hex_6f.hex_8c.Thm_GlobalTheory_HolRead_AdExt_toLie_I
import Theorems.hex_28.hex_2f.Thm_GlobalTheory_HolRead_AdExt_toLie_val
import Theorems.hex_c8.hex_7c.Thm_GlobalTheory_SmoothForms_RealPts_glue
import Theorems.hex_e1.hex_1b.Thm_GlobalTheory_SmoothForms_RealPts_realPoints
import Theorems.hex_c3.hex_2d.Thm_GlobalTheory_SmoothForms_RealPts_tauE_injective
import Theorems.hex_ae.hex_f2.Thm_GlobalTheory_SmoothForms_isExpFam_expInf
import Theorems.hex_3e.hex_94.Thm_GlobalTheory_SmoothForms_isSmoothInf_iff
import Theorems.hex_c9.hex_b7.Thm_GlobalTheory_SmoothForms_smooth_iff
import Theorems.hex_ae.hex_0c.Thm_GlobalTheory_T_differentiableOn_frames_of_killedNilpotentDerivative
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_T_exists_extension_torusEquivariant_orthonormalFrames
import Theorems.hex_e6.hex_0d.Thm_GlobalTheory_UnitFrameReal_gram_iff
import Theorems.hex_5c.hex_35.Thm_GlobalTheory_UnitFrameReal_negFirst_unit
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.UnitFrameReal
theorem unit_frames : ∀ (D : D7) (θ : InfFam D) (V : HSp D) (r : ℕ) (hr : V.rank = r) (X : Data D.host.E r) (x : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ), IsInfFam θ → ModelOf V hr X → NegFirst V X.p0 x → (∀ u y, FrIs θ V hr X x u y → IsUnitFr X y) ∧ (∀ y, IsUnitFr X y → ∃ u ∈ GinfC V, FrIs θ V hr X x u y) ∧ (∀ u, ∃ y, FrIs θ V hr X x u y) ∧ (∀ u y y', FrIs θ V hr X x u y → FrIs θ V hr X x u y' → y = y') ∧ ∀ u ∈ GinfC V, ∀ u' ∈ GinfC V, ∀ y, FrIs θ V hr X x u y → FrIs θ V hr X x u' y → u = u' := by
  intro D θ V r hr X x hθ hM hx
  subst hr
  obtain ⟨hΨ, hW⟩ := hM
  have hre : ∀ A : Matrix (Fin V.rank) (Fin V.rank) ℂ,
      Matrix.reindex (finCongr (rfl : V.rank = V.rank)) (finCongr rfl) A = A := fun _ => rfl
  have hmem : ∀ ρ, tauE D ρ ∈ X.Ψ := fun ρ => (hΨ _).2 ⟨ρ, rfl⟩
  choose s hs using fun τ : X.Ψ => (hΨ τ.1).1 τ.2
  have hU : ∀ u ρ, (archM V (θ ρ) u)ᴴ * gramAt D V ρ * archM V (θ ρ) u = gramAt D V ρ := fun u ρ =>
    GlobalTheory.FockCompare.RealAction.infMat_mem_UH hθ V u ρ
  have hxu := negFirst_unit hx
  refine ⟨fun u y h τ => ?_, fun y hy => ?_, fun u => ?_, fun u y y' h h' => ?_, fun u hu u' hu' y h h' => ?_⟩
  · rw [h (s τ) τ (hs τ), hre, hs τ, gram_iff V X hW, ← hx (s τ), conjTranspose_mul]
    conv_rhs => rw [← hU u (s τ)]
    simp only [Matrix.mul_assoc]
  · obtain ⟨u, hu, e⟩ := (GlobalTheory.SmoothForms.RealPts.glue θ hθ V).2
      (fun ρ => mat y ⟨tauE D ρ, hmem ρ⟩ * (x ρ)⁻¹) (fun ρ => by
        have h1 := (gram_iff V X hW ρ _).1 (hy ⟨tauE D ρ, hmem ρ⟩)
        rw [← hx ρ] at h1
        show (mat y ⟨tauE D ρ, hmem ρ⟩ * (x ρ)⁻¹)ᴴ * gramAt D V ρ * (mat y ⟨tauE D ρ, hmem ρ⟩ * (x ρ)⁻¹) =
          gramAt D V ρ
        calc _ = ((x ρ)⁻¹)ᴴ * ((mat y ⟨tauE D ρ, hmem ρ⟩)ᴴ * gramAt D V ρ * mat y ⟨tauE D ρ, hmem ρ⟩) * (x ρ)⁻¹ := by
              simp only [conjTranspose_mul, Matrix.mul_assoc]
          _ = (x ρ * (x ρ)⁻¹)ᴴ * gramAt D V ρ * (x ρ * (x ρ)⁻¹) := by
              rw [h1]; simp only [conjTranspose_mul, Matrix.mul_assoc]
          _ = _ := by rw [Matrix.mul_nonsing_inv _ (hxu ρ)]; simp)
    refine ⟨u, hu, fun ρ τ hτ => ?_⟩
    obtain rfl : τ = ⟨tauE D ρ, hmem ρ⟩ := Subtype.ext hτ
    rw [hre, archM_eq, e ρ, Matrix.nonsing_inv_mul_cancel_right _ _ (hxu ρ)]
  · refine ⟨fun τ => (archM V (θ (s τ)) u * x (s τ) : Matrix _ _ ℂ), fun ρ τ hτ => ?_⟩
    obtain rfl : s τ = ρ := GlobalTheory.SmoothForms.RealPts.tauE_injective D ((hs τ).symm.trans hτ)
    rfl
  · funext τ
    exact (h (s τ) τ (hs τ)).trans (h' (s τ) τ (hs τ)).symm
  · refine ((GlobalTheory.SmoothForms.RealPts.realPoints D).2 θ hθ V).2.2.1 u hu u' hu' fun ρ => ?_
    have h1 : archM V (θ ρ) u * x ρ = archM V (θ ρ) u' * x ρ :=
      (h ρ ⟨tauE D ρ, hmem ρ⟩ rfl).symm.trans (h' ρ ⟨tauE D ρ, hmem ρ⟩ rfl)
    have h2 := congrArg (· * (x ρ)⁻¹) h1
    simp only [Matrix.mul_nonsing_inv_cancel_right _ _ (hxu ρ)] at h2
    exact h2
end GlobalTheory.UnitFrameReal
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.frame_unit_correspondence : ∀ (D : D7) (θ : InfFam D) (V : HSp D) (r : ℕ) (hr : V.rank = r) (X : Data D.host.E r) (x : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ), IsInfFam θ → ModelOf V hr X → NegFirst V X.p0 x → (∀ u y, FrIs θ V hr X x u y → IsUnitFr X y) ∧ (∀ y, IsUnitFr X y → ∃ u ∈ GinfC V, FrIs θ V hr X x u y) ∧ (∀ u, ∃ y, FrIs θ V hr X x u y) ∧ (∀ u y y', FrIs θ V hr X x u y → FrIs θ V hr X x u y' → y = y') ∧ ∀ u ∈ GinfC V, ∀ u' ∈ GinfC V, ∀ y, FrIs θ V hr X x u y → FrIs θ V hr X x u' y → u = u' := by
  first | exact @GlobalTheory.UnitFrameReal.unit_frames | exact GlobalTheory.UnitFrameReal.unit_frames | (intros; apply GlobalTheory.UnitFrameReal.unit_frames <;> assumption)
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open GlobalTheory.SmoothForms GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HolRead.AdExt
variable {D : D7} {θ : InfFam D} {V : HSp D}
theorem exists_extension (D : D7) (θ : InfFam D) (V : HSp D) (r : ℕ) (hr : V.rank = r) (X : Data D.host.E r)
    (x : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) (w : D.what₂.Tau → Fin V.rank → ℤ)
    (la : ReciprocityTheory.ChartRestriction.G.FD.Wt X.Ψ r) (φ : GA D V → ℂ) (hθ : IsInfFam θ) (hM : ModelOf V hr X)
    (hx : NegFirst V X.p0 x)
    (hw : ∀ (ρ : D.what₂.Tau) (τ : X.Ψ), τ.1 = tauE D ρ → ∀ c : Fin V.rank, la τ (Fin.cast hr c) = w ρ c)
    (hφ : IsHolFor θ V x w φ) (g : GA D V) :
    ∃ Q : Frame X.Ψ r → ℂ, DifferentiableOn ℂ Q X.dom ∧
      (∀ y ∈ X.dom, ∀ b ∈ Bor X.Ψ r, Q (rmul y b) = bchar la b * Q y) ∧
      ∀ u ∈ GinfC V, ∀ y, FrIs θ V hr X x u y → Q y = φ (g * u) := by
  obtain ⟨U1, U2, -, -, U5⟩ := GlobalTheory.T.frame_unit_correspondence D θ V r hr X x hθ hM hx
  subst hr
  have R : RealPoints θ V := (RealPts.realPoints D).2 θ hθ V
  let σ : D.what₂.Tau → X.Ψ := fun ρ => ⟨tauE D ρ, (hM.1 _).2 ⟨ρ, rfl⟩⟩
  have σinj : Function.Injective σ := fun a b h => RealPts.tauE_injective D (congrArg Subtype.val h)
  have σsurj : Function.Surjective σ := fun τ => by
    obtain ⟨ρ, h⟩ := (hM.1 τ.1).1 τ.2
    exact ⟨ρ, Subtype.ext h.symm⟩
  have hxu : ∀ ρ, IsUnit (x ρ).det := fun ρ => isUnit_det_of_sign (hx ρ)
  have frIs : ∀ u y, FrIs θ V rfl X x u y ↔ ∀ ρ, mat y (σ ρ) = infMat D.sp.cm.sig V.gram (θ ρ) u * x ρ := by
    intro u y
    constructor
    · intro h ρ
      rw [h ρ (σ ρ) rfl, archM_eq]; rfl
    · intro h ρ τ e
      obtain rfl : τ = σ ρ := Subtype.ext e
      rw [h ρ, archM_eq]; rfl
  have frMul : ∀ u y k b, FrIs θ V rfl X x u y →
      (∀ ρ, infMat D.sp.cm.sig V.gram (θ ρ) k = x ρ * mat b (σ ρ) * (x ρ)⁻¹) →
      FrIs θ V rfl X x (u * k) (rmul y b) := by
    intro u y k b h hk
    rw [frIs] at h ⊢
    intro ρ
    change mat y (σ ρ) * mat b (σ ρ) = _
    rw [h, R.2.2.2.1, hk]
    simp only [Matrix.mul_assoc]
    rw [nonsing_inv_mul _ (hxu ρ), Matrix.mul_one]
  let F : Frame X.Ψ V.rank → ℂ := fun y => if h : IsUnitFr X y then φ (g * (U2 y h).choose) else 0
  have hF : ∀ u ∈ GinfC V, ∀ y, FrIs θ V rfl X x u y → F y = φ (g * u) := by
    intro u hu y h
    have hy := U1 u y h
    simp only [F, dif_pos hy]
    rw [U5 _ (U2 y hy).choose_spec.1 u hu y (U2 y hy).choose_spec.2 h]
  obtain ⟨Q, Q1, Q2⟩ := GlobalTheory.T.exists_extension_torusEquivariant_orthonormalFrames _ _ X la F (by
    intro y hy t
    obtain ⟨u, hu, h⟩ := U2 y hy
    obtain ⟨k, hk, k1, k2⟩ := exists_torus R hx hφ (fun ρ => t (σ ρ)) Finset.univ
    refine (hF (u * k) (mul_mem hu hk) _ (frMul u y k _ h fun ρ => ?_)).trans ?_
    · rw [k1, if_pos (Finset.mem_univ _)]; rfl
    rw [hF u hu y h, ← mul_assoc, k2]
    congr 1
    unfold bchar
    refine Fintype.prod_bijective σ ⟨σinj, σsurj⟩ _ _ fun ρ => ?_
    push_cast
    rw [Finset.sum_mul, Complex.exp_sum]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [diagonal_apply_eq, ← hw ρ (σ ρ) rfl c, mul_assoc, Complex.exp_int_mul]
    rfl)
  have hQ : ∀ u ∈ GinfC V, ∀ y, FrIs θ V rfl X x u y → Q y = φ (g * u) := fun u hu y h => by
    rw [Q1 y (U1 u y h), hF u hu y h]
  refine ⟨Q, GlobalTheory.T.differentiableOn_frames_of_killedNilpotentDerivative _ _ X la Q Q2 fun y hy => ?_, Q2, hQ⟩
  obtain ⟨u, hu, h⟩ := U2 y hy
  have hs : DifferentiableAt ℝ (fun Y : LieN V => φ (g * u * expInf θ V Y)) 0 :=
    (((isSmoothInf_iff φ).1 ((smooth_iff R φ).1 hφ.1) (g * u)).differentiable (by simp)) 0
  let L : Frame X.Ψ V.rank →L[ℝ] LieN V := LinearMap.toContinuousLinearMap (toLie R x σ)
  have hL : ∀ Z, L Z = toLie R x σ Z := fun _ => rfl
  have hv : ∀ Z ∈ unitLie X, ∀ ρ, (toLie R x σ Z ρ).1 = x ρ * mat Z (σ ρ) * (x ρ)⁻¹ := fun Z hZ ρ => by
    rw [toLie_val, conjAt_unitLie R hx σ hZ]
    module
  have hI : ∀ Z ∈ unitLie X, toLie R x σ (Complex.I • Z) = 0 := fun Z hZ => funext fun ρ => Subtype.ext (by
    rw [toLie_I, conjAt_unitLie R hx σ hZ, sub_self, smul_zero]; rfl)
  have key : ∀ Z ∈ unitLie X, Q (rmul y (expFr Z)) = φ (g * u * expInf θ V (L Z)) := by
    intro Z hZ
    have he := isExpFam_expInf R (toLie R x σ Z)
    rw [mul_assoc]
    refine hQ _ (mul_mem hu he.1) _ (frMul u y _ _ h fun ρ => (he.2 ρ).trans ?_)
    refine (congrArg NormedSpace.exp (hv Z hZ ρ)).trans ?_
    rw [Matrix.exp_conj _ _ ((isUnit_iff_isUnit_det _).2 (hxu ρ))]
    rfl
  have h0 : (0 : Frame X.Ψ V.rank) ∈ unitLie X := fun τ => by
    have : mat (0 : Frame X.Ψ V.rank) τ = 0 := rfl
    simp [this]
  refine ⟨(fderiv ℝ (fun Y : LieN V => φ (g * u * expInf θ V Y)) 0).comp L, ?_, ?_⟩
  · have hs' : HasFDerivAt (fun Y : LieN V => φ (g * u * expInf θ V Y))
        (fderiv ℝ (fun Y : LieN V => φ (g * u * expInf θ V Y)) 0) (L 0) := by
      rw [map_zero]; exact hs.hasFDerivAt
    have h1 := hs'.comp (0 : Frame X.Ψ V.rank) L.hasFDerivAt
    exact h1.hasFDerivWithinAt.congr key (key 0 h0)
  · intro τ c d hcd Z hZ Z' hZ' e
    obtain ⟨ρ, rfl⟩ := σsurj τ
    have e1 : toLie R x σ Z = toLie R x σ (unitFr (σ ρ) c d) := by rw [← e, map_add, hI Z' hZ', add_zero]
    have e2 : toLie R x σ Z' = -toLie R x σ (Complex.I • unitFr (σ ρ) c d) := by
      rw [← e, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, map_add, hI Z hZ, map_neg, zero_add, neg_neg]
    have at1 : ∀ Y : LieN V, (∀ ρ', ρ' ≠ ρ → (Y ρ').1 = 0) → Y = atPlace V ρ ⟨(Y ρ).1, (Y ρ).2⟩ := by
      intro Y hY
      funext ρ'
      by_cases cc : ρ' = ρ
      · subst cc; simp only [atPlace, Pi.single_eq_same]; rfl
      · simp only [atPlace, Pi.single_eq_of_ne cc]; exact Subtype.ext (hY ρ' cc)
    have z : ∀ ρ', ρ' ≠ ρ → mat (unitFr (σ ρ) c d) (σ ρ') = 0 := fun ρ' cc => by
      rw [mat_unitFr, if_neg fun e => cc (σinj e)]
    have z' : mat (unitFr (σ ρ) c d) (σ ρ) = Matrix.single c d 1 := by rw [mat_unitFr, if_pos rfl]
    have hneg : ∀ (Y : LieN V) ρ', ((-Y) ρ').1 = -(Y ρ').1 := fun _ _ => rfl
    have a1 := at1 (toLie R x σ Z) fun ρ' cc => by rw [e1, toLie_val, z ρ' cc]; simp [conjAt]
    have a2 := at1 (toLie R x σ Z') fun ρ' cc => by rw [e2, hneg, toLie_I, z ρ' cc]; simp [conjAt]
    have hk := congrFun (hφ.2.1 ρ c d hcd) (g * u)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hL, hL, a1, a2, fderiv_atPlace R _ hs,
      fderiv_atPlace R _ hs]
    have v1 : (toLie R x σ Z ρ).1 = (1 / 2 : ℂ) • (x ρ * Matrix.single c d 1 * (x ρ)⁻¹ +
        conjAt V ρ (x ρ * Matrix.single c d 1 * (x ρ)⁻¹)) := by rw [e1, toLie_val, z']
    have v2 : (toLie R x σ Z' ρ).1 = (1 / (2 * Complex.I) : ℂ) • (x ρ * Matrix.single c d 1 * (x ρ)⁻¹ -
        conjAt V ρ (x ρ * Matrix.single c d 1 * (x ρ)⁻¹)) := by
      rw [e2, hneg, toLie_I, z', ← neg_smul]
      congr 1
      field_simp
      simp
    change Rder θ V ρ (toLie R x σ Z ρ).1 φ _ + _ * Rder θ V ρ (toLie R x σ Z' ρ).1 φ _ = 0
    rw [v1, v2]
    exact hk
end GlobalTheory.HolRead.AdExt
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (θ : InfFam D) (V : HSp D) (r : ℕ) (hr : V.rank = r) (X : Data D.host.E r) (x : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) (w : D.what₂.Tau → Fin V.rank → ℤ) (la : ReciprocityTheory.ChartRestriction.G.FD.Wt X.Ψ r) (φ : GA D V → ℂ), IsInfFam θ → ModelOf V hr X → NegFirst V X.p0 x → (∀ (ρ : D.what₂.Tau) (τ : X.Ψ), τ.1 = tauE D ρ → ∀ c : Fin V.rank, la τ (Fin.cast hr c) = w ρ c) → IsHolFor θ V x w φ → ∀ g : GA D V, ∃ Q : Frame X.Ψ r → ℂ, DifferentiableOn ℂ Q X.dom ∧ (∀ y ∈ X.dom, ∀ b ∈ Bor X.Ψ r, Q (rmul y b) = bchar la b * Q y) ∧ ∀ u ∈ GinfC V, ∀ y, FrIs θ V hr X x u y → Q y = φ (g * u) := by
  first | exact @GlobalTheory.HolRead.AdExt.exists_extension | exact GlobalTheory.HolRead.AdExt.exists_extension | (intros; apply GlobalTheory.HolRead.AdExt.exists_extension <;> assumption)
