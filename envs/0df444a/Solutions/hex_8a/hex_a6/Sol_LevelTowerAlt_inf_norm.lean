-- Prove2me | solution 1 for LevelTowerAlt.inf_norm
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:25:26.332588+00:00
-- url     : https://prove2.me/submissions/412aff5e-ff28-473e-8bb5-98ebd4532f81

import Definitions.hex_be.hex_34.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_FinrankOfLieMult
import Definitions.hex_b3.hex_f5.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsGram
import Definitions.hex_c8.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductPullbackUniqueStatement
import Definitions.hex_d3.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_PadicEmbeddingDiscreteValuationRingStatement
import Definitions.hex_70.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExtendedArcUAdicUniformisationOfArcData
import Definitions.hex_e8.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegree
import Definitions.hex_7a.hex_eb.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemSpan
import Theorems.hex_e3.hex_4f.Thm_LevelTowerAlt_Gram_exists_gram
import Theorems.hex_be.hex_37.Thm_LevelTowerAlt_Gram_gram_eq
import Theorems.hex_da.hex_0b.Thm_LevelTowerAlt_exists_push
import Theorems.hex_78.hex_d4.Thm_LevelTowerAlt_exists_vec
import Theorems.hex_ca.hex_8c.Thm_LevelTowerAlt_hodgeInnerProduct_pushforward_iff
import Theorems.hex_66.hex_ee.Thm_LevelTowerAlt_left_eq_of_cart
import Theorems.hex_31.hex_4d.Thm_LevelTowerAlt_spDual_comp
import Theorems.hex_3d.hex_10.Thm_LevelTowerAlt_spMap_comp
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option linter.unusedSectionVars false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open GroundTheory.Heights₂.Heights TensorProduct
set_option linter.unusedSectionVars false
open LevelTowerAlt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {L : Type} [Field L] [NumberField L] {t' : SAB H (Sp (𝓞 L))} {B : HermitianBundle.{0} L}
  (MB : LieModel t'.G (𝟙 _) B.carrier) {ρM : 𝓞 E →+* Module.End (𝓞 L) B.carrier}
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {F : Type} [Field F] [NumberField F]
  {β : c.F →+* F} {e : L →+* F} {tK : SAB H (Sp F)} {y : Sp F ⟶ Xo.XF c} {U : Set (Xo.XF c)} {τ : E →+* ℂ}
  {φ : FrameFn Xo c} {s₁ s₂ : 𝓞 E →+* 𝓞 L}
theorem solution (hρ : MB.IsActOf t'.act.act ρM) (hfib : IsFibre (HodgeIP t'.G t'.PP.L) (𝟙 _) B MB)
    (n : SABMap tK t' (spMap (e.comp (algebraMap (𝓞 L) L)))) (mf : SABMap tK Xo.univ.t (under y))
    (hy : y ≫ pullback.snd _ _ = spMap β) (hU : Set.range y ⊆ U) (hφ : IsLineFn U τ φ)
    (hs₁ : β.comp (tauIn c τ) = (e.comp (algebraMap (𝓞 L) L)).comp s₁)
    (hs₂ : β.comp (tauIn c (ComplexEmbedding.conjugate τ)) = (e.comp (algebraMap (𝓞 L) L)).comp s₂)
    {vK : B.carrier → (epsAt (𝟙 (Sp F)) ⟶ tK.G)} {vec : B.carrier → (epsAt (under y) ⟶ Xo.univ.t.G)}
    (h1 : ∀ z, (vK z).left ≫ n.φ = spMap (dualMap (e.comp (algebraMap (𝓞 L) L))) ≫ (MB.pt z).left)
    (h2 : ∀ z, (vK z).left ≫ mf.φ = (vec z).left) {x₁ : Fin D.p → B.carrier} {x₂ : Fin D.q → B.carrier}
    (hx₁ : (∀ i, x₁ i ∈ eigSp ρM s₁) ∧ LinearIndependent (𝓞 L) x₁ ∧
      ∀ z ∈ eigSp ρM s₁, ∃ u : 𝓞 L, u ≠ 0 ∧ u • z ∈ Submodule.span (𝓞 L) (Set.range x₁))
    (hx₂ : (∀ i, x₂ i ∈ eigSp ρM s₂) ∧ LinearIndependent (𝓞 L) x₂ ∧
      ∀ z ∈ eigSp ρM s₂, ∃ u : 𝓞 L, u ≠ 0 ∧ u • z ∈ Submodule.span (𝓞 L) (Set.range x₂))
    (hfr : IsFramed U τ β y (fun k => vec (x₁ k)) fun k => vec (x₂ k)) (s : F →+* ℂ) {r : ℝ}
    (hN : HasInfNorm U τ φ (s.comp β) r) :
    r = Real.log ‖s (φ F y (fun k => vec (x₁ k)) fun k => vec (x₂ k))‖ + Real.log ‖B.gramDet (s.comp e) x₁‖ / 2 -
      Real.log ‖B.gramDet (s.comp e) x₂‖ / 2 := by
  have hg : Function.Injective ((s.comp e).comp (algebraMap (𝓞 L) L)) :=
    (s.comp e).injective.comp (IsFractionRing.injective _ _)
  have hx : spMap s ≫ spMap (e.comp (algebraMap (𝓞 L) L)) = spMap ((s.comp e).comp (algebraMap (𝓞 L) L)) :=
    (_root_.LevelTowerAlt.spMap_comp _ _).symm
  obtain ⟨wK, wec, k1, k2, k3, k4, -⟩ := exists_vec MB hρ n mf _ hg (spMap s) hx (under (spMap s ≫ y))
    (Category.assoc _ _ _)
  have hfr' : IsFramed U τ (s.comp β) (spMap s ≫ y) (fun k => wec (x₁ k)) fun k => wec (x₂ k) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Category.assoc, hy, _root_.LevelTowerAlt.spMap_comp]
    · rintro _ ⟨a, rfl⟩
      exact hU ⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩
    · rw [RingHom.comp_assoc, hs₁]
      exact k4 s₁ _ x₁ hx₁.1 hx₁.2.1 hx₁.2.2
    · rw [RingHom.comp_assoc, hs₂]
      exact k4 s₂ _ x₂ hx₂.1 hx₂.2.1 hx₂.2.2
  have hbc : ∀ z, (wec z).left = spMap (dualMap s) ≫ (vec z).left := fun z => by
    have h3 := left_eq_of_cart n s (Category.comp_id _).symm (vK z) (wK z) (by
      rw [k1, h1, ← Category.assoc, ← spDual_comp, RingHom.comp_assoc])
    rw [← k2, ← h2, h3, Category.assoc]
  have hnat := hφ.nat F ℂ s β y _ _ (spMap s ≫ y) (fun k => wec (x₁ k)) (fun k => wec (x₂ k)) hfr rfl
    (fun _ => hbc _) fun _ => hbc _
  have hgram : ∀ {m : ℕ} (x : Fin m → B.carrier), ∃ Γ, IsHodgeGram Xo.univ.t.G Xo.univ.t.PP.L (under (spMap s ≫ y))
      (fun k => wec (x k)) Γ ∧ Γ.det = B.gramDet (s.comp e) x := by
    intro m x
    obtain ⟨Γ, hΓ⟩ := Gram.exists_gram E H _ Xo.univ.t Xo.univ.proper Xo.univ.ample Xo.univ.ktriv _ m
      (fun k => wec (x k)) fun k => k3 _
    refine ⟨Γ, hΓ, ?_⟩
    have hpt : spMap ((s.comp e).comp (algebraMap (𝓞 L) L)) ≫ 𝟙 _ =
        spMap s ≫ spMap (e.comp (algebraMap (𝓞 L) L)) := (Category.comp_id _).trans hx.symm
    choose vv hvv using fun z => exists_push n hpt (wK z)
    have hl : ∀ z, MB.Lifts ((s.comp e).comp (algebraMap (𝓞 L) L)) (𝟙 t'.G.left) z (vv z) := fun z =>
      (Category.comp_id _).trans ((hvv z).symm.trans (k1 z))
    have h3 := Gram.gram_eq _ Xo.univ.t.G Xo.univ.t.PP.L _ m (fun k => wec (x k)) Γ
      (Matrix.of fun i j => (B.metric.form (s.comp e)).inner ((1 : ComplexAt (s.comp e)) ⊗ₜ[𝓞 L] x i)
        ((1 : ComplexAt (s.comp e)) ⊗ₜ[𝓞 L] x j)) Xo.univ.t.PP.isLB (fun k => k3 _) hΓ fun i j =>
      (hodgeInnerProduct_pushforward_iff mf (Category.assoc _ _ _) (k2 _) (k2 _) _).1
        ((hodgeInnerProduct_pushforward_iff n hpt (hvv _) (hvv _) _).2 (hfib (s.comp e) (x i) (x j) _ _ (hl _) (hl _)))
    rw [HermitianBundle.gramDet, h3, Matrix.det_transpose]
  obtain ⟨Γ, hΓ, e1⟩ := hgram x₁
  obtain ⟨Δ, hΔ, e2⟩ := hgram x₂
  have h4 := hN _ _ _ Γ Δ hfr' hΓ hΔ
  rw [hnat, e1, e2] at h4
  rw [← h4]
  ring
