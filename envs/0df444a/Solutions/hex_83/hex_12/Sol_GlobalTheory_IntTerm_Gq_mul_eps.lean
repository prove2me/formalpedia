-- Prove2me | solution 1 for GlobalTheory.IntTerm.Gq_mul_eps
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:48:23.554125+00:00
-- url     : https://prove2.me/submissions/25d07683-8a7e-4cfa-b659-c4c43919ef4a

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
variable {E : Type} [Field E] [NumberField E] {σ : E →+* E} {n r g : ℕ} {J : Matrix (Fin n) (Fin n) E}
  {T T' : E} {P A B : Matrix (Fin n) (Fin (r + 1)) E} {Λ : Submodule (𝓞 E) (Fin n → E)}
omit [NumberField E]
theorem solution (T T' : E) (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E) :
    Gq σ T T' (Z * eps E r) = Gq σ T T' Z := by
  have k (l : ℕ) (hl : l ≤ r + 1) : SgAlg.lead (Z * eps E r) l hl * σ (SgAlg.lead (Z * eps E r) l hl) =
      SgAlg.lead Z l hl * σ (SgAlg.lead Z l hl) := by
    have e : (Z * eps E r).submatrix (Fin.castLE hl) (Fin.castLE hl) = Z.submatrix (Fin.castLE hl) (Fin.castLE hl) *
        Matrix.diagonal fun b : Fin l => (-1 : E) ^ (r - (b : ℕ)) := by
      ext a b; simp [eps]
    have s : (∏ b : Fin l, (-1 : E) ^ (r - (b : ℕ))) * σ (∏ b : Fin l, (-1 : E) ^ (r - (b : ℕ))) = 1 := by
      simp [← Finset.prod_mul_distrib, ← mul_pow]
    rw [SgAlg.lead, e, Matrix.det_mul, Matrix.det_diagonal, map_mul, mul_mul_mul_comm, s, mul_one, SgAlg.lead]
  have k1 : (Z * eps E r).det * σ (Z * eps E r).det = Z.det * σ Z.det := k (r + 1) le_rfl
  rw [Gq, Gq, k, k1]
