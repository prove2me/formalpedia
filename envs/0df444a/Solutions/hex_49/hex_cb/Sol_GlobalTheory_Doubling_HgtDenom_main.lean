-- Prove2me | solution 1 for GlobalTheory.Doubling.HgtDenom.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:32:37.769341+00:00
-- url     : https://prove2.me/submissions/abf2b13e-fa96-46ae-8ef0-802283037e13

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemStabLocStdLatticeIffHtFinEqOne
import Definitions.hex_2a.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompositionLocal
import Theorems.hex_1a.hex_21.Thm_GlobalTheory_Doubling_HgtDenom_lat_denom
import Theorems.hex_bb.hex_f2.Thm_GlobalTheory_Doubling_HgtDenom_levi_keeps
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f7.hex_3d.Thm_GlobalTheory_Doubling_absEv_apply
import Theorems.hex_96.hex_38.Thm_GlobalTheory_Doubling_absEv_conjUnit
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_Doubling_val_detH
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling
open GlobalTheory GlobalTheory.Doubling GlobalTheory.Doubling.HgtDenom
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.Doubling.HgtDenom
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), J.det ≠ 0 →
    ∀ (Q : Matrix (Fin (n + n)) (Fin (n + n)) E) (hQ : Q = dblGram finSumFinEquiv J) (L : Submodule (𝓞 E) (Fin n → E)) [Submodule.IsLattice E L]
      (v : HeightOneSpectrum (𝓞 F)), HasIwasawa σ Q (KFin σ Q L v) → ∀ g : GLoc σ J v,
      ∃ c : Fv F v, c ≠ 0 ∧ ‖c‖₊ ≤ 1 ∧ hgtFin σ Q L v (ioH (Fv F v) σ hQ (g, 1)) = ‖c‖₊ ∧
        ∀ m : ℕ, ‖(m : Fv F v)‖₊ ≤ ‖c‖₊ → ∀ y ∈ latLoc F L v,
          m • ((matHom (Fv F v) σ J g).1 *ᵥ y) ∈ latLoc F L v ∧ m • ((matHom (Fv F v) σ J g⁻¹).1 *ᵥ y) ∈ latLoc F L v := by
  intro F E _ _ _ _ _ σ hσ n J hJ Q hQ L _ v hI g
  obtain ⟨p, k, hk, e⟩ := hI (ioH (Fv F v) σ hQ (g, 1))
  set α := leviOf finSumFinEquiv (matHom (Fv F v) σ Q) p with hα
  set γ := matHom (Fv F v) σ J g with hγ
  have hγ' : matHom (Fv F v) σ J g⁻¹ = γ⁻¹ := map_inv _ _
  have kα : ∀ x ∈ latLoc F L v, α.1 *ᵥ x ∈ latLoc F L v := fun x hx => (levi_keeps σ hQ L v g p hk e hx).2
  have kβ : ∀ x ∈ latLoc F L v, (γ⁻¹ * α).1 *ᵥ x ∈ latLoc F L v := fun x hx => by
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, ← hγ']; exact (levi_keeps σ hQ L v g p hk e hx).1
  obtain ⟨a1, a2⟩ := lat_denom hσ L v α kα
  obtain ⟨-, b2⟩ := lat_denom hσ L v _ kβ
  have hg1 : ‖Algebra.norm (Fv F v) (γ⁻¹).1.det‖₊ = 1 := by
    have := abs_detH (absEv_conjUnit σ v) hJ g⁻¹
    rwa [absEv_apply, val_detH, hγ'] at this
  rw [Units.val_mul, Matrix.det_mul, map_mul, nnnorm_mul, hg1, one_mul] at b2
  refine ⟨Algebra.norm (Fv F v) α.1.det,
    (((Matrix.isUnit_iff_isUnit_det _).1 α.isUnit).map (Algebra.norm (Fv F v))).ne_zero, a1, ?_,
    fun m hm y hy => ⟨?_, ?_⟩⟩
  · rw [e, hgtFin_mul p hk, absEv_apply]; rfl
  · have := kα _ (b2 m hm y hy)
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Units.val_mul] at this
    have e' : α * (γ⁻¹ * α)⁻¹ = γ := by group
    rwa [e'] at this
  · have := kβ _ (a2 m hm y hy)
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Units.val_mul] at this
    have e' : γ⁻¹ * α * α⁻¹ = γ⁻¹ := by group
    rwa [e', ← hγ'] at this
end GlobalTheory.Doubling.HgtDenom
