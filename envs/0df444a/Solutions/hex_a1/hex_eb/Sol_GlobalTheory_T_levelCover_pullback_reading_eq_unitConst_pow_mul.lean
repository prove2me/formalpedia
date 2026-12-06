-- Prove2me | solution 1 for GlobalTheory.T.levelCover_pullback_reading_eq_unitConst_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:40:04.530196+00:00
-- url     : https://prove2.me/submissions/2cdc6593-6b65-4d68-aaea-b549624054bb

import Mathlib
import Definitions.hex_45.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCoverPullbackReadingEqUnitConstPowMul
import Definitions.hex_65.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenScal
import Definitions.hex_af.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCoverPullbackReadingEqUnitConstPowMulStatement
import Theorems.hex_2d.hex_5c.Thm_GlobalTheory_LevRead_eq_pow_mul_of_norm_one
import Theorems.hex_d5.hex_c4.Thm_GlobalTheory_LevRead_laU_eq
import Theorems.hex_28.hex_ed.Thm_GlobalTheory_LevRead_read_pointwise
import Theorems.hex_c6.hex_cf.Thm_ReciprocityTheory_ChartRestriction_G_FD_FourierCoefficientDomain_isOpen_dom
import Theorems.hex_35.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_exists_borel_orthonormal_move
import Theorems.hex_9c.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_norm_diagonal_minor_one
import Theorems.hex_ef.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_flag_domain_frames_connected
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.AllWt GlobalTheory.LevGeo GlobalTheory.LevPull GlobalTheory.FieldBC
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LevRead
section Flag
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
theorem exists_pow_of_pointwise (X₂ X : Data E r) (δ : GL (Fin r) E) (hΨ : ∀ τ : E →+* ℂ, τ ∈ X₂.Ψ ↔ τ ∈ X.Ψ) {ι : Type}
    (m : ι → ℕ) (la₂ : ι → Wt X₂.Ψ r) (la : ι → Wt X.Ψ r)
    (hla : ∀ i (τ : E →+* ℂ) (h₂ : τ ∈ X₂.Ψ) (h₁ : τ ∈ X.Ψ) (a : Fin r), la₂ i ⟨τ, h₂⟩ a = la i ⟨τ, h₁⟩ a)
    (Q₂ : ι → Frame X₂.Ψ r → ℂ) (Q : ι → Frame X.Ψ r → ℂ)
    (hQ₂ : ∀ i, X₂.IsSec (la₂ i) (Q₂ i)) (hQ : ∀ i, X.IsSec (la i) (Q i))
    (hdom : ∀ x ∈ X₂.dom, ∀ x', GlobalTheory.LevModel.Moved X₂ X δ x x' → x' ∈ X.dom)
    (hpt : ∀ x ∈ X₂.dom, ∀ x', GlobalTheory.LevModel.Moved X₂ X δ x x' →
      ∃ t : ℂ, ((∀ τ i, ‖dmin X₂.Gm x τ i‖ = 1) → ‖t‖ = 1) ∧ ∀ i, Q₂ i x = t ^ m i * Q i x') :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ i, ∀ x ∈ X₂.dom, ∀ x', GlobalTheory.LevModel.Moved X₂ X δ x x' → Q₂ i x = u ^ m i * Q i x' := by
  let G : Frame X₂.Ψ r → Frame X.Ψ r := fun x τ =>
    ((δ : Matrix (Fin r) (Fin r) E).map τ.1 * mat x ⟨τ.1, (hΨ τ.1).2 τ.2⟩ : Matrix (Fin r) (Fin r) ℂ)
  have hGrel : ∀ x, GlobalTheory.LevModel.Moved X₂ X δ x (G x) := fun x τ h₂ h₁ => rfl
  have hGdom : ∀ x ∈ X₂.dom, G x ∈ X.dom := fun x hx => hdom x hx (G x) (hGrel x)
  have hGdiff : Differentiable ℂ G := by
    refine differentiable_pi.2 fun τ => differentiable_pi.2 fun a => differentiable_pi.2 fun b => ?_
    simp only [G, mat, Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply]
    fun_prop
  have hPd : ∀ i, DifferentiableOn ℂ (fun x => Q i (G x)) X₂.dom := fun i =>
    (hQ i).1.comp hGdiff.differentiableOn hGdom
  have hg : ∀ x ∈ X₂.dom, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ i : ι, Q₂ i x = c ^ m i * Q i (G x) := by
    intro x hxd
    obtain ⟨b, hb, hyd, hyo⟩ := ReciprocityTheory.ChartRestriction.G.PullbackSections.exists_borel_orthonormal_move X₂ hxd
    obtain ⟨t, hmod, hrd⟩ := hpt (rmul x b) hyd (G (rmul x b)) (hGrel _)
    have ht1 : ‖t‖ = 1 := hmod (fun τ i => ReciprocityTheory.ChartRestriction.G.PullbackSections.norm_diagonal_minor_one _ hyo τ i)
    refine ⟨t, ht1, fun i => ?_⟩
    let b₁ : Frame X.Ψ r := fun τ => b ⟨τ.1, (hΨ τ.1).2 τ.2⟩
    have hb₁ : b₁ ∈ Bor X.Ψ r := fun τ => hb ⟨τ.1, (hΨ τ.1).2 τ.2⟩
    have e1 := hrd i
    have e2 : Q₂ i (rmul x b) = bchar (la₂ i) b * Q₂ i x := (hQ₂ i).2.1 x hxd b hb
    have e3 : G (rmul x b) = rmul (G x) b₁ := by
      funext τ
      simp only [G, rmul, b₁, mat]
      exact (Matrix.mul_assoc ((δ : Matrix (Fin r) (Fin r) E).map τ.1) (mat x ⟨τ.1, (hΨ τ.1).2 τ.2⟩) (mat b ⟨τ.1, (hΨ τ.1).2 τ.2⟩)).symm
    have e4 : Q i (rmul (G x) b₁) = bchar (la i) b₁ * Q i (G x) := (hQ i).2.1 (G x) (hGdom x hxd) b₁ hb₁
    have e5 : bchar (la₂ i) b = bchar (la i) b₁ := by
      unfold bchar
      refine Fintype.prod_equiv (Equiv.subtypeEquivRight (fun τ => hΨ τ)) _ _ (fun τ => ?_)
      refine Finset.prod_congr rfl (fun a _ => ?_)
      rw [hla i τ.1 τ.2 ((hΨ τ.1).1 τ.2) a]
      rfl
    have e6 : bchar (la₂ i) b ≠ 0 := by
      unfold bchar
      refine Finset.prod_ne_zero_iff.2 fun τ _ => Finset.prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ ?_
      have hdet : (mat b τ).det ≠ 0 := (hb τ).1
      rw [Matrix.det_of_upperTriangular (M := mat b τ) (fun a c h => (hb τ).2 a c h)] at hdet
      simpa [mat] using Finset.prod_ne_zero_iff.1 hdet a (Finset.mem_univ _)
    apply mul_left_cancel₀ e6
    rw [← e2, e1, e3, e4, ← e5]
    ring
  classical
  let g : Frame X₂.Ψ r → ℂ := fun x => if h : x ∈ X₂.dom then (hg x h).choose else 1
  have hg1 : ∀ x ∈ X₂.dom, ‖g x‖ = 1 := fun x h => by
    simp only [g, dif_pos h]; exact (hg x h).choose_spec.1
  have hgr : ∀ i : ι, ∀ x ∈ X₂.dom, Q₂ i x = g x ^ m i * Q i (G x) := fun i x h => by
    simp only [g, dif_pos h]; exact (hg x h).choose_spec.2 i
  obtain ⟨u, hu1, hu⟩ := eq_pow_mul_of_norm_one X₂.dom (ReciprocityTheory.ChartRestriction.G.FD.FourierCoefficientDomain.isOpen_dom _)
    (ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.flag_domain_frames_connected r X₂).isPreconnected m Q₂ (fun i x => Q i (G x)) g
    (fun i => (hQ₂ i).1) hPd hg1 hgr
  refine ⟨u, hu1, fun i x hxd x' hm => ?_⟩
  have hx' : x' = G x := by
    funext τ
    exact hm τ.1 ((hΨ τ.1).2 τ.2) τ.2
  rw [hx']
  exact hu i x hxd
end Flag
end GlobalTheory.LevRead
end
end
section
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.AllWt GlobalTheory.LevGeo GlobalTheory.LevPull GlobalTheory.FieldBC
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LevRead
theorem reading_pull : ∀ (D : D7) (j : ℕ) (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E) (Dw : Datum H) (l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ D.R.r) (dict : ∀ σ : c.F →+* ℂ, GA D (D.sp.W j) → Σ k, Frame ((U σ).X k).Ψ D.R.r) (d : DeltaDat Xo c 0) (U₂ : ∀ σ : d.c₂.F →+* ℂ, Unf d.Xo₂ d.c₂ σ D.R.r) (dict₂ : ∀ σ : d.c₂.F →+* ℂ, GA D (D.sp.W j) → Σ k, Frame ((U₂ σ).X k).Ψ D.R.r), Laws D j Xo c U dict → Laws D j d.Xo₂ d.c₂ U₂ dict₂ → d.IsLev → ∀ σ₂, GoodEmb d.c₂ σ₂ → ∀ (k₂ : (U₂ σ₂).Comp) (k : (U (σ₂.comp (d.eF : c.F →+* d.c₂.F))).Comp) (δ : GL (Fin D.R.r) D.host.E), ((U₂ σ₂).X k₂).Gm = ((U (σ₂.comp (d.eF : c.F →+* d.c₂.F))).X k).Gm → (∀ v w, herm ((U₂ σ₂).X k₂).Gm ((δ : Matrix (Fin D.R.r) (Fin D.R.r) D.host.E).mulVec v) ((δ : Matrix (Fin D.R.r) (Fin D.R.r) D.host.E).mulVec w) = herm ((U₂ σ₂).X k₂).Gm v w) → GlobalTheory.LevModel.Over d σ₂ (U (σ₂.comp (d.eF : c.F →+* d.c₂.F))) (U₂ σ₂) k₂ k δ → ∃ t : ℂ, ‖t‖ = 1 ∧ ∀ (a : (D.host.E →+* ℂ) × ℕ → ℕ) (n : ℕ), Dom a n → ∀ f ∈ sec Xo c a n, ∀ g ∈ sec d.Xo₂ d.c₂ a n, Pull d f g → ∀ (x : Frame ((U₂ σ₂).X k₂).Ψ D.R.r) (x' : Frame ((U (σ₂.comp (d.eF : c.F →+* d.c₂.F))).X k).Ψ D.R.r), x ∈ ((U₂ σ₂).X k₂).dom → GlobalTheory.LevModel.Moved ((U₂ σ₂).X k₂) ((U (σ₂.comp (d.eF : c.F →+* d.c₂.F))).X k) δ x x' → Even n → rdU (U₂ σ₂) g k₂ x = t ^ n * rdU (U (σ₂.comp (d.eF : c.F →+* d.c₂.F))) f k x' := by
  intro D j H Dw l Xo c U dict d U₂ dict₂ hL hL₂ _ σ₂ hσ₂ k₂ k δ _ _ hOver
  have hσ : GoodEmb c (σ₂.comp (d.eF : c.F →+* d.c₂.F)) := hσ₂
  have hU₂ : IsUnf (U₂ σ₂) := hL₂.unf σ₂ hσ₂
  have hU₁ : IsUnf (U (σ₂.comp (d.eF : c.F →+* d.c₂.F))) := hL.unf _ hσ
  have hrel : relab d.c₂ σ₂ = relab c (σ₂.comp (d.eF : c.F →+* d.c₂.F)) := by
    funext τ
    ext x
    rfl
  have hΨ : ∀ τ : D.host.E →+* ℂ, τ ∈ ((U₂ σ₂).X k₂).Ψ ↔ τ ∈ ((U (σ₂.comp (d.eF : c.F →+* d.c₂.F))).X k).Ψ :=
    fun τ => by rw [(hU₂.2.1 k₂).2 τ, (hU₁.2.1 k).2 τ]
  let ι := {p : ((D.host.E →+* ℂ) × ℕ → ℕ) × ℕ × Rul Xo c × Rul d.Xo₂ d.c₂ //
    Dom p.1 p.2.1 ∧ p.2.2.1 ∈ sec Xo c p.1 p.2.1 ∧ p.2.2.2 ∈ sec d.Xo₂ d.c₂ p.1 p.2.1 ∧ Pull d p.2.2.1 p.2.2.2}
  obtain ⟨u, hu1, hu⟩ := exists_pow_of_pointwise ((U₂ σ₂).X k₂) ((U (σ₂.comp (d.eF : c.F →+* d.c₂.F))).X k) δ hΨ (ι := ι)
    (fun i => i.1.2.1) (fun i => laU (U₂ σ₂) i.1.1 i.1.2.1 k₂) (fun i => laU (U (σ₂.comp (d.eF : c.F →+* d.c₂.F))) i.1.1 i.1.2.1 k)
    (fun i τ h₂ h₁ a => laU_eq (U₂ σ₂) (U (σ₂.comp (d.eF : c.F →+* d.c₂.F))) k₂ k ((hU₂.2.1 k₂).1.trans (hU₁.2.1 k).1.symm) hrel _ _ τ h₂ h₁ a)
    (fun i => rdU (U₂ σ₂) i.1.2.2.2 k₂) (fun i => rdU (U (σ₂.comp (d.eF : c.F →+* d.c₂.F))) i.1.2.2.1 k)
    (fun i => hU₂.2.2.2.2.1 i.1.1 i.1.2.1 i.2.1 i.1.2.2.2 i.2.2.2.1 k₂)
    (fun i => hU₁.2.2.2.2.1 i.1.1 i.1.2.1 i.2.1 i.1.2.2.1 i.2.2.1 k)
    (fun x hx x' hm => (hOver x hx x' hm).1)
    (fun x hx x' hm => by
      obtain ⟨t, hmod, ht⟩ := read_pointwise d σ₂ (U (σ₂.comp (d.eF : c.F →+* d.c₂.F))) (U₂ σ₂) k₂ k δ hOver x hx x' hm
      exact ⟨t, hmod, fun i => ht i.1.1 i.1.2.1 i.1.2.2.1 i.2.2.1 i.1.2.2.2 i.2.2.2.2⟩)
  refine ⟨u, hu1, fun a n hDom f hf g hg hP x x' hxd hm _ => ?_⟩
  exact hu ⟨(a, n, f, g), hDom, hf, hg, hP⟩ x hxd x' hm
end GlobalTheory.LevRead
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
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.AllWt GlobalTheory.LevGeo GlobalTheory.LevPull GlobalTheory.FieldBC
open scoped ENNReal
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (j : ℕ) (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E) (Dw : Datum H) (l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ D.R.r) (dict : ∀ σ : c.F →+* ℂ, GA D (D.sp.W j) → Σ k, Frame ((U σ).X k).Ψ D.R.r) (d : DeltaDat Xo c 0) (U₂ : ∀ σ : d.c₂.F →+* ℂ, Unf d.Xo₂ d.c₂ σ D.R.r) (dict₂ : ∀ σ : d.c₂.F →+* ℂ, GA D (D.sp.W j) → Σ k, Frame ((U₂ σ).X k).Ψ D.R.r), Laws D j Xo c U dict → Laws D j d.Xo₂ d.c₂ U₂ dict₂ → d.IsLev → ∀ σ₂, GoodEmb d.c₂ σ₂ → ∀ (k₂ : (U₂ σ₂).Comp) (k : (U (σ₂.comp (d.eF : c.F →+* d.c₂.F))).Comp) (δ : GL (Fin D.R.r) D.host.E), ((U₂ σ₂).X k₂).Gm = ((U (σ₂.comp (d.eF : c.F →+* d.c₂.F))).X k).Gm → (∀ v w, herm ((U₂ σ₂).X k₂).Gm ((δ : Matrix (Fin D.R.r) (Fin D.R.r) D.host.E).mulVec v) ((δ : Matrix (Fin D.R.r) (Fin D.R.r) D.host.E).mulVec w) = herm ((U₂ σ₂).X k₂).Gm v w) → GlobalTheory.LevModel.Over d σ₂ (U (σ₂.comp (d.eF : c.F →+* d.c₂.F))) (U₂ σ₂) k₂ k δ → ∃ t : ℂ, ‖t‖ = 1 ∧ ∀ (a : (D.host.E →+* ℂ) × ℕ → ℕ) (n : ℕ), Dom a n → ∀ f ∈ sec Xo c a n, ∀ g ∈ sec d.Xo₂ d.c₂ a n, Pull d f g → ∀ (x : Frame ((U₂ σ₂).X k₂).Ψ D.R.r) (x' : Frame ((U (σ₂.comp (d.eF : c.F →+* d.c₂.F))).X k).Ψ D.R.r), x ∈ ((U₂ σ₂).X k₂).dom → GlobalTheory.LevModel.Moved ((U₂ σ₂).X k₂) ((U (σ₂.comp (d.eF : c.F →+* d.c₂.F))).X k) δ x x' → Even n → rdU (U₂ σ₂) g k₂ x = t ^ n * rdU (U (σ₂.comp (d.eF : c.F →+* d.c₂.F))) f k x' := by
  first | exact @GlobalTheory.LevRead.reading_pull | exact GlobalTheory.LevRead.reading_pull | (intros; apply GlobalTheory.LevRead.reading_pull <;> assumption)
