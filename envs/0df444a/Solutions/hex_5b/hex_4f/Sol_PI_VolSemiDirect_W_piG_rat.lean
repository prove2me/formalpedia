-- Prove2me | solution 1 for PI.VolSemiDirect.W.piG_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:53:05.485996+00:00
-- url     : https://prove2.me/submissions/3a66413e-5b78-4e4b-8c18-1b26abe45777

import Mathlib
import Definitions.hex_f0.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjStep
import Definitions.hex_ab.hex_fc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjRat
import Theorems.hex_1c.hex_4f.Thm_PI_VolSemiDirect_W_datE_hyp
import Theorems.hex_65.hex_2c.Thm_PI_VolSemiDirect_W_lin_rat
import Theorems.hex_01.hex_20.Thm_PI_VolSemiDirect_W_Pi_rat
import Theorems.hex_1d.hex_b5.Thm_PI_VolSemiDirect_W_single_rat
import Theorems.hex_43.hex_28.Thm_Formalism_UG_P_hform_mulVec
import Theorems.hex_0e.hex_cc.Thm_PI_VolSemiDirect_W_PG_Dat_Pi_comp
import Theorems.hex_eb.hex_17.Thm_PI_VolSemiDirect_W_PG_Dat_Pi_id
import Theorems.hex_8d.hex_a2.Thm_PI_VolSemiDirect_W_PG_Dat_Pi_uni
import Theorems.hex_c5.hex_fd.Thm_PI_VolSemiDirect_W_stabilizer_fixes_frame_vector


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolSemiDirect PI.VolSemiDirect.W
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R]
  {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E} {r : ℕ} {P : Frame E M r} {T : F}
namespace PI.VolSemiDirect.W
theorem _root_.solution (hinj : Function.Injective (inclR (F := F) R : E →+* R ⊗[F] E))
    (hσσ : ∀ x, σ (σ x) = x) (hJ : IsHermND σ J) (hP : P.IsStd σ J T)
    (g : HA R σ J) (hg : g ∈ S0 R σ J P) (hr : g ∈ HFinIn R σ J) :
    piG hσσ hJ hP g hg ∈ HFinIn R σ J := by
  obtain ⟨γ, hγU, hγ⟩ := Subgroup.mem_map.1 (Subgroup.mem_subgroupOf.1 hr)
  have H := datE_hyp hσσ hJ hP
  have hrinj : Function.Injective (ratV (F := F) R : (Fin M → E) → Fin M → R ⊗[F] E) := by
    intro x y h
    funext i
    exact hinj (congrFun h i)
  have hUJ : ∀ δ ∈ Formalism.UG.UJ (σ : E →+* E) J,
      (datE σ J P T).Uni (Matrix.mulVecLin (δ : Matrix (Fin M) (Fin M) E)) := by
    intro δ hδ x y
    show Formalism.UG.hform (σ : E →+* E) J (_ *ᵥ x) (_ *ᵥ y) = Formalism.UG.hform (σ : E →+* E) J x y
    rw [Formalism.UG.P.hform_mulVec]
    have : Formalism.UG.cT (σ : E →+* E) (δ : Matrix (Fin M) (Fin M) E) * J *
        (δ : Matrix (Fin M) (Fin M) E) = J := hδ
    rw [this]
  have hfix : ∀ w, lin R σ J g (ratV (F := F) R w) = ratV (F := F) R w →
      (γ : Matrix (Fin M) (Fin M) E) *ᵥ w = w := by
    intro w hw
    rw [lin_rat R g γ hγ] at hw
    exact hrinj hw
  have hFe : (datE σ J P T).FixEZ (Matrix.mulVecLin (γ : Matrix (Fin M) (Fin M) E)) :=
    ⟨fun a => hfix _ (stabilizer_fixes_frame_vector R σ J P hg a), hfix _ (stabilizer_fixes_normal_vector hg)⟩
  have hinv : ∀ w, (γ : Matrix (Fin M) (Fin M) E) *ᵥ w = w →
      ((γ⁻¹ : GL (Fin M) E) : Matrix (Fin M) (Fin M) E) *ᵥ w = w := by
    intro w hw
    conv_lhs => rw [← hw]
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  have hFe' : (datE σ J P T).FixEZ
      (Matrix.mulVecLin ((γ⁻¹ : GL (Fin M) E) : Matrix (Fin M) (Fin M) E)) :=
    ⟨fun a => hinv _ (hFe.1 a), hinv _ hFe.2⟩
  let S := Matrix.mulVecLin (γ : Matrix (Fin M) (Fin M) E)
  let S' := Matrix.mulVecLin ((γ⁻¹ : GL (Fin M) E) : Matrix (Fin M) (Fin M) E)
  have hSS' : S ∘ₗ S' = LinearMap.id := by
    apply LinearMap.ext; intro v
    simp only [S, S', LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec, LinearMap.id_apply]
  have hS'S : S' ∘ₗ S = LinearMap.id := by
    apply LinearMap.ext; intro v
    simp only [S, S', LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec, LinearMap.id_apply]
  have hc1 : (datE σ J P T).Pi S ∘ₗ (datE σ J P T).Pi S' = LinearMap.id := by
    apply LinearMap.ext; intro v
    rw [LinearMap.comp_apply, PG.Dat.Pi_comp H hFe.1 hFe' (hUJ _ ((Formalism.UG.UJ _ J).inv_mem hγU)),
      hSS', PG.Dat.Pi_id H]
    rfl
  have hc2 : (datE σ J P T).Pi S' ∘ₗ (datE σ J P T).Pi S = LinearMap.id := by
    apply LinearMap.ext; intro v
    rw [LinearMap.comp_apply, PG.Dat.Pi_comp H hFe'.1 hFe (hUJ _ hγU), hS'S, PG.Dat.Pi_id H]
    rfl
  let γ' : GL (Fin M) E :=
    { val := LinearMap.toMatrix' ((datE σ J P T).Pi S)
      inv := LinearMap.toMatrix' ((datE σ J P T).Pi S')
      val_inv := by rw [← LinearMap.toMatrix'_comp, hc1, LinearMap.toMatrix'_id]
      inv_val := by rw [← LinearMap.toMatrix'_comp, hc2, LinearMap.toMatrix'_id] }
  have hγ'U : γ' ∈ Formalism.UG.UJ (σ : E →+* E) J := by
    show Formalism.UG.cT (σ : E →+* E) (LinearMap.toMatrix' ((datE σ J P T).Pi S)) * J *
      LinearMap.toMatrix' ((datE σ J P T).Pi S) = J
    apply uj_of_uni
    intro x y
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    exact PG.Dat.Pi_uni H hFe (hUJ _ hγU) x y
  refine Subgroup.mem_subgroupOf.2 (Subgroup.mem_map.2 ⟨γ', hγ'U, Units.ext ?_⟩)
  show (LinearMap.toMatrix' ((datE σ J P T).Pi S)).map (inclR (F := F) R) =
    piMat (P := P) (T := T) g
  ext i j
  rw [Matrix.map_apply, piMat, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply,
    single_rat R j, Pi_rat R g γ hγ]
  rfl
end PI.VolSemiDirect.W
