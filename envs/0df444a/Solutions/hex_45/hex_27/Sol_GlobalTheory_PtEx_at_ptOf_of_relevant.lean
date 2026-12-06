-- Prove2me | solution 1 for GlobalTheory.PtEx.at_ptOf_of_relevant
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T02:00:50.377762+00:00
-- url     : https://prove2.me/submissions/93d7bb2f-daa8-45da-aaa4-b3ffadab5c74

import Mathlib
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_6e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetNeZeroOfSignature
import Theorems.hex_ce.hex_be.Thm_GlobalTheory_IntTerm_Gq_mul
import Theorems.hex_ad.hex_64.Thm_GlobalTheory_IntTerm_LieN_of_mul
import Theorems.hex_b3.hex_d7.Thm_GlobalTheory_IntTerm_LiesAt_mul
import Theorems.hex_b5.hex_03.Thm_GlobalTheory_IntTerm_Term_at_ptOf
import Theorems.hex_4f.hex_f1.Thm_GlobalTheory_IntTerm_cT_mul
import Theorems.hex_ae.hex_04.Thm_GlobalTheory_IntTerm_isFrame_mul
import Theorems.hex_e2.hex_f7.Thm_GlobalTheory_IntTerm_isFrame_recFrame
import Theorems.hex_b1.hex_c2.Thm_GlobalTheory_IntTerm_isHermU_gram
import Theorems.hex_28.hex_15.Thm_GlobalTheory_IntTerm_normOf_eq
import Theorems.hex_eb.hex_8d.Thm_GlobalTheory_IntTerm_pairM_mul
import Theorems.hex_38.hex_d0.Thm_GlobalTheory_IntTerm_strict_conj
import Theorems.hex_ff.hex_7d.Thm_GlobalTheory_IntTerm_up_inv
import Theorems.hex_1f.hex_fb.Thm_GlobalTheory_IntTerm_up_mul_inv
import Theorems.hex_c1.hex_5e.Thm_GlobalTheory_IntTerm_up_one
import Theorems.hex_94.hex_12.Thm_GlobalTheory_PtEx_cT_cT
import Theorems.hex_04.hex_83.Thm_GlobalTheory_PtEx_det_Zhat_ne_zero
import Theorems.hex_20.hex_c6.Thm_GlobalTheory_PtEx_exists_lo_mono_up
import Theorems.hex_86.hex_23.Thm_GlobalTheory_PtEx_exists_point
import Theorems.hex_5b.hex_36.Thm_GlobalTheory_PtEx_inversion_of_relevant
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
namespace GlobalTheory.IntTerm
section Basic
variable {E : Type} [Field E] [NumberField E] {σ : E →+* E} {n r g : ℕ} {J : Matrix (Fin n) (Fin n) E}
  {T T' : E} {P A B : Matrix (Fin n) (Fin (r + 1)) E} {Λ : Submodule (𝓞 E) (Fin n → E)}
namespace Term
variable (t : Term σ J T' g P)
end Term
end Basic
end GlobalTheory.IntTerm
end
end
section
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
namespace GlobalTheory.IntTerm
variable {E : Type} [Field E]
section Field
variable {σ : E →+* E} {n r : ℕ} {J s Y : Matrix (Fin n) (Fin n) E} {P P' : Matrix (Fin n) (Fin (r + 1)) E}
  {u v A Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
theorem Relevant.mul (h : Relevant σ J P P') (hu : IsUp u) (hv : IsUp v) : Relevant σ J (P * u) (P' * v) := by
  intro Y A A' h1 h2
  have := h _ _ _ (h1.of_mul hu) (h2.of_mul hv)
  rwa [(strict_conj (up_inv hu) hu h1.2.1).2, (strict_conj (up_inv hv) hv h2.2.1).2] at this
end Field
end GlobalTheory.IntTerm
end
end
section
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.IntTerm
namespace GlobalTheory.PtEx
variable {E : Type} [Field E]
section Generic
variable {σ : E →+* E} {n r : ℕ} {J : Matrix (Fin n) (Fin n) E} {T T' : E}
  {P P' : Matrix (Fin n) (Fin (r + 1)) E} {Z A A' : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
variable [CharZero E]
theorem exists_liesAt (hσ : ∀ x, σ (σ x) = x) (hJ : IsHermU σ J) (hP : IsFrame σ J T P)
    (hP' : IsFrame σ J T' P') (eZ : Z = pairM σ J P' P) (hZ : Z.det ≠ 0) (hG : Gq σ T T' Z ≠ 0)
    (hR : Relevant σ J P P') : ∃ w, LiesAt w Z := by
  obtain ⟨l, u, w, d, hl, hu, hd, e⟩ := exists_lo_mono_up hZ
  set M : Matrix (Fin (r + 1)) (Fin (r + 1)) E := Matrix.of fun a b => if a = w b then d b else 0 with hM
  have hv : IsUp (cT σ l) := fun i j =>
    ⟨fun h => by simp [cT, (hl j i).1 h], fun h => by simp [cT, (hl j i).2 h.symm]⟩
  have e1 : cT σ (cT σ l)⁻¹ * l = 1 := by
    conv_lhs => enter [2]; rw [← cT_cT hσ l]
    rw [← _root_.GlobalTheory.IntTerm.cT_mul, up_mul_inv hv]
    ext i j
    simp [cT, Matrix.one_apply, eq_comm]
  have e2 : M = pairM σ J (P' * u⁻¹) (P * (cT σ l)⁻¹) := by
    rw [pairM_mul, ← eZ, e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e1, Matrix.one_mul, Matrix.mul_assoc,
      up_mul_inv hu, Matrix.mul_one]
  have h1 : M.det ≠ 0 := fun h => hZ (by rw [e, Matrix.det_mul, Matrix.det_mul, h, mul_zero, zero_mul])
  have h2 : Gq σ T T' M ≠ 0 := by rwa [e, Gq_mul T T' hl hu] at hG
  obtain ⟨p, hp⟩ := exists_point w (fun b => d b * (-1) ^ (r - (b : ℕ)))
    (fun a => mul_ne_zero (hd a) (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))) fun a b hab hw => by
      obtain ⟨k1, k2⟩ := inversion_of_relevant hσ hJ.1 (isFrame_mul hP (up_inv hv)) (isFrame_mul hP' (up_inv hu))
        hd e2 hM h1 h2 (hR.mul (up_inv hv) (up_inv hu)) hab hw
      refine ⟨k1, ?_⟩
      rw [k2, show r - (a : ℕ) = r - (b : ℕ) + 1 by have := b.2; omega, pow_succ]
      ring
  refine ⟨p, e ▸ LiesAt.mul ⟨1, 1, fun _ _ => ⟨fun h => Matrix.one_apply_ne h.ne,
    fun h => h ▸ Matrix.one_apply_eq _⟩, up_one, ?_⟩ hl hu⟩
  rw [hp, Matrix.one_mul, Matrix.mul_one]
  ext i j
  simp [eps, hM]
end Generic
end GlobalTheory.PtEx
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
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.IntTerm
open GlobalTheory GlobalTheory.PtEx
variable {E : Type} [Field E]
open Formalism.BasicNotions
open scoped ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u u' : D.what₂.Word}
theorem solution (t : RecTerm D u u') (hR : t.relevant) (hG : t.G ≠ 0) : t.At t.ptOf := by
  have hZ := det_Zhat_ne_zero t hG
  rw [Term.G, normOf_eq (isFrame_recFrame D u)] at hG
  exact t.at_ptOf (exists_liesAt star_star (isHermU_gram _) (isFrame_recFrame D u) t.adm.1.1 rfl hZ hG hR)
