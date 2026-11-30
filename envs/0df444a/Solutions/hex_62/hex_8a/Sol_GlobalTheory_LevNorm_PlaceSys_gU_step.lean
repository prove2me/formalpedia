-- Prove2me | solution 1 for GlobalTheory.LevNorm.PlaceSys.gU_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:40:22.776053+00:00
-- url     : https://prove2.me/submissions/0707f69d-6473-4a61-8324-f5bc9af0ba0d

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_48.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryScalarMulIntegralLocalToGlobal
import Theorems.hex_d8.hex_ed.Thm_GlobalTheory_LevNorm_PlaceSys_gU_cT_smul
import Theorems.hex_c6.hex_d6.Thm_GlobalTheory_LevNorm_PlaceSys_gU_mapMatrix_smul
import Theorems.hex_3d.hex_c7.Thm_GlobalTheory_LevNorm_PlaceSys_gU_scal_conj
import Theorems.hex_85.hex_c7.Thm_GlobalTheory_LevNorm_PlaceSys_gU_comp_sigma
import Theorems.hex_8c.hex_63.Thm_GlobalTheory_LevNorm_PlaceSys_e_injective
import Theorems.hex_09.hex_ec.Thm_GlobalTheory_LevNorm_PlaceSys_exists_conj
import Theorems.hex_3f.hex_5d.Thm_GlobalTheory_LevNorm_PlaceSys_exists_single
import Theorems.hex_93.hex_3a.Thm_P2M_GlobalTheory_LevNorm_PlaceSys_ext__63138a82fe48


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG Formalism.L2.DIV GlobalTheory.LevNorm
noncomputable section
open GlobalTheory GlobalTheory.LevNorm GlobalTheory.LevNorm.PlaceSys
variable {A : Type} [CommRing A] {S : Subring A} {P : Type} {k : P → Type} [∀ Q, Field (k Q)] {r : ∀ Q, S →+* k Q}
  (Z : PlaceSys A S P k r) {σ : A →+* A}
namespace GlobalTheory.LevNorm.PlaceSys
theorem _root_.solution (hσ : ∀ a, σ (σ a) = a) (hS : ∀ a ∈ S, σ a ∈ S) {n : ℕ} (G : GL (Fin n) S)
    (m : GL (Fin n) A) (hm : m ∈ UJ σ ((bc S.subtype G : GL (Fin n) A) : Matrix (Fin n) (Fin n) A))
    (hscal : ∀ Q, IsScal (Z.O Q) (bc (Z.p Q) m)) {a a' : P} (ha : σ (Z.e a) = Z.e a') (hne : a ≠ a') :
    ∃ (z : A) (m₁ : GL (Fin n) A), z * σ z = 1 ∧
      (m : Matrix (Fin n) (Fin n) A) = z • (m₁ : Matrix (Fin n) (Fin n) A) ∧
      m₁ ∈ UJ σ ((bc S.subtype G : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) ∧
      (∀ Q, IsScal (Z.O Q) (bc (Z.p Q) m₁)) ∧ (∀ Q, Q ≠ a → Q ≠ a' → bc (Z.p Q) m₁ = bc (Z.p Q) m) ∧
      (∃ y : GL (Fin n) (Z.O a), bc (Z.O a).subtype y = bc (Z.p a) m₁) ∧
      (∃ y : GL (Fin n) (Z.O a'), bc (Z.O a').subtype y = bc (Z.p a') m₁) := by
  obtain ⟨s, hs, hsO⟩ := Z.exists_conj hS ha
  obtain ⟨c, x, hc⟩ := hscal a
  have hc' : (Z.p a).mapMatrix (m : Matrix (Fin n) (Fin n) A) =
      (c : Z.K a) • ((bc (Z.O a).subtype x : GL (Fin n) (Z.K a)) : Matrix (Fin n) (Fin n) (Z.K a)) := hc
  obtain ⟨y, hy⟩ := gU_scal_conj Z hs hsO G m hm c x hc'
  have hsc : s c ≠ 0 := (map_ne_zero s).2 c.ne_zero
  obtain ⟨α, hα1, hα2⟩ := Z.exists_single a ((c : Z.K a) - 1)
  obtain ⟨β, hβ1, hβ2⟩ := Z.exists_single a' ((s c)⁻¹ - 1)
  set z : A := 1 + α + β with hz
  have pa : Z.p a z = c := by rw [hz, map_add, map_add, map_one, hα1, hβ2 a hne]; ring
  have pa' : Z.p a' z = (s c)⁻¹ := by rw [hz, map_add, map_add, map_one, hα2 a' (Ne.symm hne), hβ1]; ring
  have po : ∀ Q, Q ≠ a → Q ≠ a' → Z.p Q z = 1 := fun Q h1 h2 => by
    rw [hz, map_add, map_add, map_one, hα2 Q h1, hβ2 Q h2]; ring
  have σinj : ∀ u v, σ u = σ v → u = v := fun u v h => by rw [← hσ u, h, hσ]
  have einj := Z.e_injective
  have hzz : z * σ z = 1 := by
    refine Z.ext' fun Q => ?_
    obtain ⟨R, hR, t, ht⟩ := gU_comp_sigma Z hσ hS Q
    rw [map_mul, ← ht, map_one]
    by_cases hQa : Q = a
    · subst hQa
      have hRa' : R = a' := einj (σinj _ _ (by rw [hR, ← ha, hσ]))
      subst hRa'
      obtain ⟨w, hw⟩ := Z.surj Q c
      have e : t (s c) = c := by rw [← hw, hs, ht, hσ]
      rw [pa, pa', map_inv₀, e, mul_inv_cancel₀ c.ne_zero]
    · by_cases hQa' : Q = a'
      · subst hQa'
        have hRa : R = a := einj (σinj _ _ (by rw [hR, ha]))
        subst hRa
        obtain ⟨w, hw⟩ := Z.surj R c
        have e : t c = s c := by rw [← hw, hs, ht]
        rw [pa', pa, e, inv_mul_cancel₀ hsc]
      · have hR1 : R ≠ a := fun h => hQa' (einj (by rw [← hR, h, ha]))
        have hR2 : R ≠ a' := fun h => hQa (einj (by rw [← hR, h, ← ha, hσ]))
        rw [po Q hQa hQa', po R hR1 hR2, map_one, mul_one]
  have hzz' : σ z * z = 1 := by rw [mul_comm]; exact hzz
  let m₁ : GL (Fin n) A := ⟨σ z • (m : Matrix (Fin n) (Fin n) A), z • ((m⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A),
    by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hzz', one_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one],
    by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hzz, one_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one]⟩
  have hm₁ : (m₁ : Matrix (Fin n) (Fin n) A) = σ z • (m : Matrix (Fin n) (Fin n) A) := rfl
  have pm : ∀ Q, (Z.p Q).mapMatrix (m₁ : Matrix (Fin n) (Fin n) A) =
      Z.p Q (σ z) • (Z.p Q).mapMatrix (m : Matrix (Fin n) (Fin n) A) := fun Q => by
    rw [hm₁]; exact gU_mapMatrix_smul _ _ _
  have pσ : ∀ Q, Z.p Q z * Z.p Q (σ z) = 1 := fun Q => by rw [← map_mul, hzz, map_one]
  refine ⟨z, m₁, hzz, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm₁, smul_smul, hzz, one_smul]
  · show cT σ (m₁ : Matrix (Fin n) (Fin n) A) * _ * (m₁ : Matrix (Fin n) (Fin n) A) = _
    have hm' : cT σ (m : Matrix (Fin n) (Fin n) A) * ((bc S.subtype G : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) *
        (m : Matrix (Fin n) (Fin n) A) = ((bc S.subtype G : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) := hm
    rw [hm₁, gU_cT_smul, hσ, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hzz, one_smul, hm']
  · intro Q
    obtain ⟨cQ, xQ, hQ⟩ := hscal Q
    have h0 : Z.p Q (σ z) ≠ 0 := right_ne_zero_of_mul_eq_one (pσ Q)
    refine ⟨Units.mk0 _ h0 * cQ, xQ, ?_⟩
    show (Z.p Q).mapMatrix (m₁ : Matrix (Fin n) (Fin n) A) = _
    rw [pm, Units.val_mul, Units.val_mk0, ← smul_smul]
    exact congrArg _ hQ
  · intro Q h1 h2
    apply Units.ext
    show (Z.p Q).mapMatrix (m₁ : Matrix (Fin n) (Fin n) A) = (Z.p Q).mapMatrix (m : Matrix (Fin n) (Fin n) A)
    have e : Z.p Q (σ z) = 1 := by have := pσ Q; rwa [po Q h1 h2, one_mul] at this
    rw [pm, e, one_smul]
  · refine ⟨x, Units.ext ?_⟩
    show _ = (Z.p a).mapMatrix (m₁ : Matrix (Fin n) (Fin n) A)
    have e : Z.p a (σ z) = (c : Z.K a)⁻¹ := (inv_eq_of_mul_eq_one_right (by rw [← pa]; exact pσ a)).symm
    rw [pm, e, hc', smul_smul, inv_mul_cancel₀ c.ne_zero, one_smul]
  · refine ⟨y, Units.ext ?_⟩
    show _ = (Z.p a').mapMatrix (m₁ : Matrix (Fin n) (Fin n) A)
    have e : Z.p a' (σ z) = s c :=
      (inv_eq_of_mul_eq_one_right (by rw [← pa']; exact pσ a')).symm.trans (inv_inv _)
    rw [pm, e, hy, smul_smul, mul_inv_cancel₀ hsc, one_smul]
end GlobalTheory.LevNorm.PlaceSys
