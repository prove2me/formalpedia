-- Prove2me | solution 1 for PositivityTheory.Mix.planeOK
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:23:28.328276+00:00
-- url     : https://prove2.me/submissions/be6d388d-4882-4231-b1a3-184d048a07d5

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_fd.hex_c3.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_PlaneGen
import Definitions.hex_bc.hex_5d.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_PlaneAd
import Theorems.hex_6b.hex_94.Thm_PositivityTheory_Mix_conj_conj
import Theorems.hex_bc.hex_7a.Thm_PositivityTheory_Mix_bf_inc
import Theorems.hex_a6.hex_4d.Thm_PositivityTheory_Mix_bf_smul_l
import Theorems.hex_9a.hex_a5.Thm_PositivityTheory_Mix_inc_mulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.Mix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n k : ℕ}
private theorem vec_eq {m : ℕ} (z : Fin m → AE F E) : z = ∑ j, z j • incV F (Pi.single j 1) := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, incV, Pi.single_apply, apply_ite, map_one, map_zero, smul_eq_mul, mul_one, mul_zero]
  simp

private theorem bf_sum_l {R : Type} [CommRing R] {c : R →+* R} {J : Matrix (Fin n) (Fin n) R} {m : ℕ} (u : Fin m → Fin n → R) (v) :
    bf c J (∑ j, u j) v = ∑ j, bf c J (u j) v := sum_dotProduct _ _ _


theorem solution {B : Base F E} (hB : B.IsGood σ) {Y : Spc F E n} {Y₁ : Spc F E k} {H : Plane E n k} {i₀ i₁ : ℕ}
    (hH : H.IsAdapted σ B Y Y₁ i₀ i₁) (ε : ℤˣ) (hJ : ∀ i j, σ (Y.J j i) = ((ε : ℤ) : E) * Y.J i j) (hd : Y.J.det ≠ 0)
    (hL : Y.L.IsLattice E) :
    PlaneOK (cA σ).toRingHom (incM F Y.J) ((ε : ℤ) : AE F E) (incV F H.x) (incV F H.y) (incM F H.ι) := by
  have cc : ∀ a : AE F E, cA σ (cA σ a) = a := fun a => by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a e =>
      change a ⊗ₜ σ (σ e) = _
      rw [conj_conj hB]
  have orth : ∀ w : Fin n → E, (∀ u, form σ Y.J (H.ι *ᵥ u) w = 0) → ∀ z,
      bf (cA σ).toRingHom (incM F Y.J) (incM F H.ι *ᵥ z) (incV F w) = 0 := fun w hw z => by
    rw [vec_eq z, Matrix.mulVec_sum, bf_sum_l]
    exact Finset.sum_eq_zero fun j _ => by rw [Matrix.mulVec_smul, bf_smul_l, inc_mulVec, bf_inc, hw, map_zero, mul_zero]
  have sp : ∀ v : Fin n → E, ∃ (s t : E) (u : Fin k → E), v = s • H.x + H.ι *ᵥ u + t • H.y := fun v => by
    have hv : v ∈ Submodule.span E (Y.L : Set (Fin n → E)) := hL.span_eq_top ▸ Submodule.mem_top
    induction hv using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨s, t, u, -, -, -, e⟩ := hH.split z hz
      exact ⟨s, t, u, e⟩
    | zero => exact ⟨0, 0, 0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨s, t, u, rfl⟩ := ha
      obtain ⟨s', t', u', rfl⟩ := hb
      exact ⟨s + s', t + t', u + u', by rw [Matrix.mulVec_add]; module⟩
    | smul a b _ hb =>
      obtain ⟨s, t, u, rfl⟩ := hb
      exact ⟨a * s, a * t, a • u, by rw [Matrix.mulVec_smul]; module⟩
  refine ⟨cc, by rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp, map_intCast _ _, fun i j => ?_,
    by rw [bf_inc, hH.xx, map_zero], by rw [bf_inc, hH.yy, map_zero], by rw [bf_inc, hH.xy, map_one],
    orth _ fun u => (hH.orth u).1, orth _ fun u => (hH.orth u).2, fun v => ?_, fun v hv => ?_⟩
  · change inclR (F := F) (AF F) (σ (Y.J j i)) = _ * inclR (F := F) (AF F) (Y.J i j)
    rw [hJ, map_mul, map_intCast]
  · choose s t u e using fun j : Fin n => sp (Pi.single j 1)
    refine ⟨∑ j, v j * inclR (F := F) (AF F) (s j), ∑ j, v j * inclR (F := F) (AF F) (t j), ∑ j, v j • incV F (u j), ?_⟩
    conv_lhs => rw [vec_eq v]
    rw [Finset.sum_smul, Finset.sum_smul, Matrix.mulVec_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_smul, inc_mulVec, e j]
    funext i
    simp only [incV, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]
    ring
  · have hu : IsUnit (incM F Y.J).det := by
      have := (isUnit_iff_ne_zero.2 hd).map (inclR (F := F) (E := E) (AF F))
      rwa [RingHom.map_det] at this
    have h0 : v ᵥ* incM F Y.J = 0 := funext fun j => by
      have := hv (Pi.single j 1)
      have e : (fun l => (cA σ).toRingHom ((Pi.single j 1 : Fin n → AE F E) l)) = Pi.single j 1 := funext fun l => by
        by_cases h : l = j <;> simp [Pi.single_apply, h]
      rw [bf, e, Matrix.dotProduct_mulVec] at this
      simpa using this
    have := congrArg (· ᵥ* (incM F Y.J)⁻¹) h0
    simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hu] using this
