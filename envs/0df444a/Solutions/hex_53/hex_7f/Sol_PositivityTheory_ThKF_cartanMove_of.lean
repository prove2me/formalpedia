-- Prove2me | solution 1 for PositivityTheory.ThKF.cartanMove_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:57:34.985603+00:00
-- url     : https://prove2.me/submissions/790ff3fa-3c75-4e30-8739-122b99b91f01

import Definitions.hex_06.hex_a7.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanConj
import Definitions.hex_c8.hex_45.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanA
import Definitions.hex_17.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_EvIHalfTrace
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_db.hex_9a.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_Cartan
import Theorems.hex_e4.hex_a4.Thm_PositivityTheory_RL_actsLaws
import Theorems.hex_b3.hex_1f.Thm_PositivityTheory_RL_derEx
import Theorems.hex_34.hex_f2.Thm_PositivityTheory_ThKF_Cart_at_act
import Theorems.hex_da.hex_29.Thm_PositivityTheory_ThKF_Cart_exists_conj
import Theorems.hex_f1.hex_8a.Thm_PositivityTheory_ThKF_Cart_intertw
import Theorems.hex_4f.hex_79.Thm_PositivityTheory_ThKF_Cart_pol_le
import Theorems.hex_94.hex_13.Thm_PositivityTheory_ThKF_Cart_rho_zero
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
noncomputable section
open PositivityTheory PositivityTheory.ThKF
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.RealLift
open Cart
theorem solution (hO : ArchOp) : CartanMove := by
  intro F E _ _ _ _ _ σ B n d X W M χX χW om r s r' s' hp X₂ W₂ M₂ hco hp₂ h hh eh
  obtain ⟨g, hg, eg⟩ := Cart.exists_conj (σ := σ) hp.base.cm B.emb X 1 one_ne_zero X₂.θ
    (fun w => by rw [one_smul]; exact hp.herm.sig w) (fun w => by rw [one_smul]; exact hp.herm.cartan w)
    fun w => by rw [one_smul]; exact hp₂.herm.cartan w
  refine ⟨g, hg, eg, fun T hT => ?_⟩
  obtain ⟨D, hD⟩ := PositivityTheory.RL.derEx F E σ _ _ _ B.ψ _ _ M.co hp.base.std
  have hD1 : ∀ u, At (evI F) u → ∀ f f₁ : SInf F (Fin n × Fin d), ActsD (evI F) (M.heisLine B.ψ u) f f₁ ↔ f₁ = D u f :=
    fun u hu f f₁ =>
      have a := (PositivityTheory.RL.actsLaws F _ f (D u f) f).1 (M.heisLine B.ψ u) (fun _ => rho_zero _ _) (hD u hu f).1
      ⟨fun e => (PositivityTheory.RL.actsLaws F _ f f₁ _).2.2.1 _ e a, fun e => e ▸ a⟩
  have hD2 : ∀ u, At (evI F) u → ∀ f f₁ : SInf F (Fin n × Fin d), ActsD (evI F) (M₂.heisLine B.ψ u) f f₁ ↔ f₁ = D u f := by
    have : ∀ u, M₂.heisLine B.ψ u = M.heisLine B.ψ u := fun u => funext fun t => by
      unfold Model.heisLine; rw [hco]; rfl
    simp only [this]
    exact hD1
  have mm : ∀ {m : ℕ} {J : Matrix (Fin m) (Fin m) E} (x : UA σ J), mat x * mat x⁻¹ = 1 ∧ mat x⁻¹ * mat x = 1 :=
    fun x => ⟨Units.mul_inv x.1, Units.inv_mul x.1⟩
  have inv : ∀ {m : ℕ} {Y : Spc F E m} (x : UA σ Y.J), x ∈ UAt σ Y (evI F) → x⁻¹ ∈ UAt σ Y (evI F) := fun x hx c hc => by
    have : mat x⁻¹ - 1 = -(mat x⁻¹ * (mat x - 1)) := by rw [Matrix.mul_sub, (mm x).2, Matrix.mul_one, neg_sub]
    rw [this, smul_neg, ← Matrix.mul_smul, hx c hc, Matrix.mul_zero, neg_zero]
  have can : ∀ (x : UA σ X.J) (y : UA σ W.J) (u : Matrix (Fin n) (Fin d) (AE F E)),
      mat x * (mat x⁻¹ * u * (mat y⁻¹)ᵀ) * (mat y)ᵀ = u := fun x y u => by
    calc _ = (mat x * mat x⁻¹) * u * (mat y * mat y⁻¹)ᵀ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = u := by rw [(mm x).1, (mm y).1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have flip : ∀ {m : ℕ} {J : Matrix (Fin m) (Fin m) E} (x : UA σ J) w (θ θ₂ : Matrix (Fin m) (Fin m) ℂ),
      (mat x).map (piInf (B.emb w)) * θ₂ = θ * (mat x).map (piInf (B.emb w)) →
      (mat x⁻¹).map (piInf (B.emb w)) * θ = θ₂ * (mat x⁻¹).map (piInf (B.emb w)) := fun x w θ θ₂ e => by
    have e1 : (mat x).map (piInf (B.emb w)) * (mat x⁻¹).map (piInf (B.emb w)) = 1 := by
      rw [← Matrix.map_mul, (mm x).1, Matrix.map_one _ (map_zero _) (map_one _)]
    have e2 := mul_eq_one_comm.1 e1
    calc _ = (mat x⁻¹).map (piInf (B.emb w)) * (θ * (mat x).map (piInf (B.emb w))) * (mat x⁻¹).map (piInf (B.emb w)) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, e1, Matrix.mul_one]
      _ = _ := by rw [← e, ← Matrix.mul_assoc, e2, Matrix.one_mul]
  obtain ⟨T', hT', -⟩ := hO F E σ B n d X W M χX χW om r s r' s' hp g⁻¹ (inv g hg) h⁻¹ (inv h hh)
  have hD' := fun u hu f => (hD u hu f).1
  have l1 := pol_le M M₂ B.ψ B.emb (fun u f => D u f) hD1 hD2 (T : _ →ₗ[ℂ] _) (mat g⁻¹) (mat h⁻¹)
    (fun u hu f => by
      have := intertw hp D hD' hT _ (at_act hu (mat g⁻¹) (mat h⁻¹)) f
      rwa [can] at this)
    (fun u hu => ⟨_, at_act hu (mat g) (mat h), by simpa using can g⁻¹ h⁻¹ u⟩)
    (fun w => flip g w _ _ (eg w)) fun w => flip h w _ _ (eh w)
  have l2 := pol_le M₂ M B.ψ B.emb (fun u f => D u f) hD2 hD1 (T' : _ →ₗ[ℂ] _) (mat g) (mat h)
    (fun u hu f => by
      have := intertw hp D hD' hT' _ (at_act hu (mat g) (mat h)) f
      have c := can g⁻¹ h⁻¹ u
      rw [inv_inv, inv_inv] at c
      rwa [c] at this)
    (fun u hu => ⟨_, at_act hu (mat g⁻¹) (mat h⁻¹), can g h u⟩) eg eh
  refine le_antisymm l1 fun f hf => ⟨T' f, l2 ⟨f, hf, rfl⟩, ?_⟩
  have a1 : SA (om 1) f (T (T' f)) := fun φ hφ => by
    rw [← hT.1 _ φ hφ, ← hT'.1 _ φ hφ, ← Module.End.mul_apply, ← map_mul, Prod.mk_mul_mk, mul_inv_cancel, mul_inv_cancel]
    rfl
  have a2 : SA (om 1) f f := fun φ _ => by rw [map_one]; rfl
  exact (PositivityTheory.RL.actsLaws F _ f _ _).2.2.2.1 _ ((PositivityTheory.RL.actsLaws F _ f _ f).2.1 _ (map_zero _) a1)
    ((PositivityTheory.RL.actsLaws F _ f _ f).2.1 _ (map_zero _) a2)
