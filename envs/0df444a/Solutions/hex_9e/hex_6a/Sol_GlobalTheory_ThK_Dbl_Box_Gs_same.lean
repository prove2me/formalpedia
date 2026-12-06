-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Box.Gs.same
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T01:25:47.841707+00:00
-- url     : https://prove2.me/submissions/f8124584-e241-403e-9313-a3cd3f960380

import Mathlib
import Definitions.hex_17.hex_fa.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinB
import Definitions.hex_b7.hex_ef.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinV
import Theorems.hex_c8.hex_be.Thm_GlobalTheory_CompanionTheory_Twist_FockLogDeriv_main
import Theorems.hex_d6.hex_92.Thm_GlobalTheory_ThK_Dbl_Box_exists_rel
import Theorems.hex_31.hex_11.Thm_GlobalTheory_ThK_Dbl_Box_gau_of
import Theorems.hex_9c.hex_33.Thm_GlobalTheory_ThK_Dbl_Box_linForm_add
import Theorems.hex_9a.hex_3e.Thm_GlobalTheory_ThK_Dbl_Box_nf_add
import Theorems.hex_b8.hex_c4.Thm_GlobalTheory_ThK_Dbl_Box_opp
import Theorems.hex_0d.hex_c1.Thm_GlobalTheory_ThK_Dbl_Dense_dop_apply
import Theorems.hex_a6.hex_63.Thm_GlobalTheory_ThK_Dbl_Dense_linForm_apply
import Theorems.hex_6d.hex_ee.Thm_GlobalTheory_ThK_Dbl_Dense_trace_mul_eq_zero
import Theorems.hex_98.hex_85.Thm_P2M_GlobalTheory_ThK_Dbl_Box_exists_real_structure__57ac87f9f63c
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.ThK.Dbl.Box
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl.Dense
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {κ β : Type} [Fintype κ] [Fintype β] {m n : ℕ}
variable {e : Matrix (Fin m) β (AE F E) ≃ₗ[AF F] (κ → AF F) × (κ → AF F)} {τ : ∀ w : InfinitePlace F, EmbOver E w}
  {ε ε' : InfinitePlace F → ℤˣ} {θ : InfinitePlace F → Matrix (Fin m) (Fin m) ℂ} {θ' : InfinitePlace F → Matrix β β ℂ}
  {f f' : SInf F κ}
theorem Gs.gau (h : IsCMExt F E σ) (hf : Gs e τ ε θ θ' f) (h0 : f ≠ 0) : ∃ k, Gau f k := by
  let C : InfinitePlace F → Matrix (Fin m) β ℂ →ₗ[ℝ] Matrix (Fin m) β ℂ := fun w =>
    { toFun := fun x => (((ε w : ℤ) : ℂ) * Complex.I) • (θ w * x * (θ' w)ᵀ)
      map_add' := fun x y => by rw [Matrix.mul_add, Matrix.add_mul, smul_add]
      map_smul' := fun t x => by
        simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
        rw [smul_comm] }
  obtain ⟨S, J, sAt, sev, sJ⟩ := exists_real_structure' σ h τ e C
  let T : (κ → mixedEmbedding.mixedSpace F) →ₗ[ℝ] (κ → mixedEmbedding.mixedSpace F) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun y b => linForm b y) (fun y y' b => map_add _ y y') (fun t y b => map_smul _ t y)
      (fun y b b' => by simp only [linForm_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib, map_add])
      (fun t y b => by simp only [linForm_apply, Pi.smul_apply, mul_smul_comm, ← Finset.smul_sum, map_smul])
  obtain ⟨k, hk⟩ := GlobalTheory.CompanionTheory.Twist.FockLogDeriv.main T (fun b hb => funext fun i => trace_mul_eq_zero _ fun y => by
      have : linForm b (Pi.single i y) = 0 := hb _
      rw [linForm_apply, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp), Pi.single_eq_same, mul_comm] at this
      exact this) J f h0 fun p y => by
    have := congrArg (fun g : SInf F κ => g y) (hf (S p) (S (J p)) (sAt _) (sAt _) fun w => sJ p w)
    have e1 : ∀ q, nf (e (S q)).1 = q.1 := fun q => (sev q).1
    have e2 : ∀ q, nf (e (S q)).2 = q.2 := fun q => (sev q).2
    simp only [dd0, SchwartzMap.smul_apply, smul_eq_mul, dop_apply, e1, e2] at this
    exact this
  exact ⟨k, gau_of h0 hk⟩
end GlobalTheory.ThK.Dbl.Box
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
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Box
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl.Dense
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {κ β : Type} [Fintype κ] [Fintype β] {m n : ℕ}
variable {e : Matrix (Fin m) β (AE F E) ≃ₗ[AF F] (κ → AF F) × (κ → AF F)} {τ : ∀ w : InfinitePlace F, EmbOver E w}
  {ε ε' : InfinitePlace F → ℤˣ} {θ : InfinitePlace F → Matrix (Fin m) (Fin m) ℂ} {θ' : InfinitePlace F → Matrix β β ℂ}
  {f f' : SInf F κ}
theorem solution (h : IsCMExt F E σ) (hf : Gs e τ ε θ θ' f) (hf' : Gs e τ ε' θ θ' f') (h0 : f ≠ 0) (h0' : f' ≠ 0) :
    Gs e τ ε θ θ' f' := by
  intro u u' hu hu' hr
  obtain ⟨k, g⟩ := hf.gau h h0
  obtain ⟨k', g'⟩ := hf'.gau h h0'
  obtain ⟨u'', hu'', hr'⟩ := exists_rel (τ := τ) (θ := θ) (θ' := θ') h ε' u
  have hv : At (evI F) (u' - u'') := fun c hc => by rw [smul_sub, hu' c hc, hu'' c hc, sub_zero]
  obtain ⟨v', hv', hs⟩ := exists_rel (τ := τ) (θ := θ) (θ' := θ') h ε (u' - u'')
  have hs' : Rel τ ε' θ θ' (u' - u'') (-v') := fun w => by
    rw [Matrix.map_neg _ (map_neg _), hs w, Matrix.map_sub _ (map_sub _), hr w, hr' w, ← sub_smul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← neg_smul]
    congr 1
    rcases Int.units_eq_one_or (ε w) with a | a <;> rcases Int.units_eq_one_or (ε' w) with b | b <;> simp [a, b]
  have h2 := hf' _ _ hv (fun c hc => by rw [smul_neg, hv' c hc, neg_zero]) hs'
  have en : ∀ z : κ → AF F, nf (-z) = -nf z := fun z => funext fun i =>
    map_neg (InfiniteAdeleRing.ringEquiv_mixedSpace F) (z i).1
  have el : ∀ b : κ → mixedEmbedding.mixedSpace F, linForm (-b) = -linForm b := fun b => by
    exact ContinuousLinearMap.ext fun y => by
      simp only [linForm_apply, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, map_neg, ContinuousLinearMap.neg_apply]
  rw [map_neg, dd0, Prod.fst_neg, Prod.snd_neg, en, en, el] at h2
  obtain ⟨a0, l0⟩ := opp g g' (hf _ _ hv hv' hs) h2
  rw [← hf' u u'' hu hu'' hr', ← sub_add_cancel u' u'', map_add, dd0, Prod.fst_add, Prod.snd_add, nf_add, nf_add,
    linForm_add, a0, l0, zero_add, zero_add, dd0]
