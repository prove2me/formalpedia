-- Prove2me | solution 1 for GlobalTheory.HolDict.BaseFrame.baseFr_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T02:03:30.54083+00:00
-- url     : https://prove2.me/submissions/06d4cd47-da17-4608-b7bb-bca3299541ba

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_79.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProduct
import Definitions.hex_af.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesModelUnitaryIrreducibleOrthonormal
import Definitions.hex_6e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDomainFramesEqGramFramesUnitary
import Definitions.hex_65.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RationalPointsAdelicUnitaryEqUnitary
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_53.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneAddSmulMemUnitary
import Definitions.hex_43.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFrameOfRealizationModels
import Theorems.hex_ca.hex_5c.Thm_GlobalTheory_HolDict_BaseFrame_archM_det
import Theorems.hex_18.hex_df.Thm_GlobalTheory_HolDict_BaseFrame_archM_mul
import Theorems.hex_88.hex_4d.Thm_GlobalTheory_HolDict_BaseFrame_conj_eq
import Theorems.hex_9c.hex_a7.Thm_GlobalTheory_HolDict_BaseFrame_nNeg_eq
import Theorems.hex_b7.hex_b2.Thm_GlobalTheory_Member_RatElt_rational_elements
import Theorems.hex_d1.hex_5b.Thm_GlobalTheory_RealLift_exists_real_lift
import Theorems.hex_fd.hex_82.Thm_GlobalTheory_SmoothForms_RealPts_infEmb_unique
import Theorems.hex_4e.hex_49.Thm_GlobalTheory_SmoothForms_RealPts_tauE_cm
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.BaseFrame
open ReciprocityTheory.ChartRestriction.G.FD
variable {D : D7}
theorem solution {V W : HSp D} (hV : V = W) {S : D.what₂.Tau → SPar} (M : DSModel W S) {θ : InfFam D} (hθ : IsInfFam θ)
    {r : ℕ} (hr : V.rank = r) (hr' : W.rank = r) {Comp : Type} {X : Comp → Data D.host.E r}
    {dict : GA D V → Σ k, Frame (X k).Ψ r} {Kf : Subgroup (GA D V)}
    {th : ∀ c, (X c).Ψ → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} (hth : ∀ k τ, IsInfEmb τ.1 (th k τ))
    (hd : DictIsUnif V dict Kf th hr) {x₀ : (D.host.E →+* ℂ) → Matrix (Fin r) (Fin r) ℂ} (hx : IsModelBaseFrameFamily M hr' x₀)
    (hΨ : ∀ k ρ, tauE D ρ ∈ (X k).Ψ) (hW : ∀ k, ModelW V hr (X k)) (ho : ∀ k, IsOrthogonalFrame (X k) x₀)
    (hf : ∀ h, ∃ γ ∈ GQ V, ∀ τ : (X (dict h).1).Ψ, mat (dict h).2 τ =
      Matrix.reindex (finCongr hr) (finCongr hr) (archM V (th (dict h).1 τ) (γ * h)) * x₀ τ.1) :
    BaseFr M θ hr' (castDict hV dict) := by
  subst hV
  subst hr
  show BaseFr M θ rfl dict
  have hx' : ∀ ρ, x₀ (tauE D ρ) = x0Mat M ρ := hx
  have hΨ' : ∀ k (τ : D.host.E →+* ℂ), τ ∈ (X k).Ψ ↔ ∃ ρ, τ = tauE D ρ := fun k τ => by
    refine ⟨fun h => ?_, fun ⟨ρ, h⟩ => h ▸ hΨ k ρ⟩
    have h1 := ((X k).cmType τ).1 h
    obtain ⟨ρ, hρ⟩ := (GlobalTheory.SmoothForms.RealPts.tauE_cm D τ).2 (fun ⟨ρ, hρ⟩ => h1 (hρ ▸ hΨ k ρ))
    exact ⟨ρ, hρ.symm⟩
  have hθ' : ∀ k ρ (τ : (X k).Ψ), τ.1 = tauE D ρ → th k τ = θ ρ := fun k ρ τ e =>
    GlobalTheory.SmoothForms.RealPts.infEmb_unique _ _ _ (hth k τ) (e ▸ hθ ρ)
  have hf' : ∀ g c x, dict g = ⟨c, x⟩ → ∃ γ ∈ GQ V, ∀ ρ (τ : (X c).Ψ), τ.1 = tauE D ρ →
      mat x τ = archM V (θ ρ) (γ * g) * x0Mat M ρ := by
    intro g c x hg
    have := hf g
    rw [hg] at this
    obtain ⟨γ, hγ, h⟩ := this
    refine ⟨γ, hγ, fun ρ τ e => ?_⟩
    rw [h τ, hθ' c ρ τ e, e, hx']
    rfl
  refine ⟨hΨ', fun k ρ => nNeg_eq M ρ (X k).p0_le ?_, fun h => ?_⟩
  · have h1 := ho k _ (hΨ k ρ)
    have hGm : (X k).Gm = -V.gramᵀ := (hW k).1
    rwa [hGm, hx'] at h1
  obtain ⟨γ, hγ, hfr⟩ := hf' h _ _ rfl
  refine ⟨γ, hγ, hfr, ?_⟩
  obtain ⟨-, -, ⟨x0, h0, h3⟩, -⟩ := hd
  obtain ⟨hdom, g, hg⟩ := h0 (dict h).1
  obtain ⟨β, -, hβ⟩ := hf' g _ _ hg
  obtain ⟨L, hL, -, -, -, -, -, -, -, hH⟩ := GlobalTheory.RealLift.exists_real_lift D θ V hθ
  have calc1 : ∀ u ρ (τ : (X (dict h).1).Ψ), τ.1 = tauE D ρ →
      mat (rmul (dict h).2 (archMat V th rfl x0 u (dict h).1)) τ = archM V (θ ρ) (γ * h) *
        ((archM V (θ ρ) (β * g))⁻¹ * archM V (θ ρ) u * archM V (θ ρ) (β * g)) * x0Mat M ρ ∧ (x0Mat M ρ).det ≠ 0 := by
    intro u ρ τ e
    have hy := (hdom τ).1
    rw [hβ ρ τ e, det_mul] at hy
    have hy' := right_ne_zero_of_mul hy
    refine ⟨?_, hy'⟩
    show (mat (dict h).2 τ * ((mat (x0 (dict h).1) τ)⁻¹ * archM V (th (dict h).1 τ) u * mat (x0 (dict h).1) τ) :
      Mt V.rank) = _
    rw [hfr ρ τ e, hβ ρ τ e, hθ' _ ρ τ e, Matrix.mul_inv_rev]
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hy'.isUnit]
  have central : ∀ ρ m, (archM V (θ ρ) (β * g))⁻¹ * m * archM V (θ ρ) (β * g) = m := by
    classical
    intro ρ
    have : Countable D.host.E := Finsupp.Countable.of_moduleFinite (R := ℚ)
    refine conj_eq (S := Set.range (tauE D ρ)) (hH ρ).1 (hH ρ).2 (archM_det V (θ ρ) (γ * h)) (archM_det V _ _)
      (Set.countable_range _) fun u hu => ?_
    have hu' : (Pi.mulSingle ρ u : D.what₂.Tau → Mt V.rank) ∈ UG (gramAt D V) := fun ρ' => by
      by_cases c : ρ' = ρ
      · subst c
        rwa [Pi.mulSingle_eq_same]
      · rw [Pi.mulSingle_eq_of_ne c]
        show (1 : Mt V.rank)ᴴ * _ * 1 = _
        simp
    obtain ⟨h1, h2⟩ := hL _ hu'
    have h2' := h2 ρ
    rw [Pi.mulSingle_eq_same] at h2'
    obtain ⟨γ', -, e1⟩ := h3 h _ h1
    obtain ⟨δ, hδ, e2⟩ := hf' _ _ _ e1
    let τ : (X (dict h).1).Ψ := ⟨tauE D ρ, hΨ _ ρ⟩
    obtain ⟨c1, c2⟩ := calc1 (L (Pi.mulSingle ρ u)) ρ τ rfl
    have e3 : γ'.1.map (tauE D ρ) *
        mat (rmul (dict h).2 (archMat V th rfl x0 (L (Pi.mulSingle ρ u)) (dict h).1)) τ = _ := e2 ρ τ rfl
    obtain ⟨r1, -, -, -, r5⟩ := GlobalTheory.Member.RatElt.rational_elements D V
    obtain ⟨ε, hε⟩ := (r1 _).1 (mul_mem hγ (inv_mem hδ))
    have e4 := (r5 _ _ hε).2 _ _ (hθ ρ)
    refine ⟨(ε.1 * γ'.1).map (tauE D ρ), fun i j => ⟨_, rfl⟩, ?_⟩
    rw [c1, h2', ← Matrix.mul_assoc] at e3
    have e5 := congrArg (· * (x0Mat M ρ)⁻¹) e3
    simp only [Matrix.mul_nonsing_inv_cancel_right _ _ c2.isUnit] at e5
    rw [Matrix.map_mul, Matrix.mul_assoc, e5, ← e4, ← archM_mul, ← h2', ← archM_mul, h2']
    congr 1
    group
  intro u hu
  obtain ⟨γ', hγ', e1⟩ := h3 h u hu
  refine ⟨γ', hγ', _, e1, fun ρ τ e => ?_⟩
  rw [(calc1 u ρ τ e).1, central, ← archM_mul]
  rfl
