-- Prove2me | solution 1 for GlobalTheory.T.stabilizer_transitive_adelic_unit_length_vectors
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:32:10.837805+00:00
-- url     : https://prove2.me/submissions/aab6d1da-d6c1-4a2c-8c6b-ba22a1e5b0c0

import Mathlib
import Definitions.hex_48.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerTransitiveAdelicUnitLengthVectors
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_fa.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerTransitiveAdelicUnitLengthVectorsStatement
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Theorems.hex_43.hex_88.Thm_Formalism_HermitianLatticesTheory_dualBasic_mem_dual
import Theorems.hex_19.hex_f1.Thm_Formalism_HermitianLatticesTheory_locDual
import Theorems.hex_ca.hex_99.Thm_Formalism_L2_Pj_unramBridge_holds
import Theorems.hex_a7.hex_9d.Thm_Formalism_UG_P_hermitian_form_symmetry_holds
import Theorems.hex_c0.hex_63.Thm_GlobalTheory_FinOrbit_exists_perp_basis
import Theorems.hex_95.hex_5e.Thm_GlobalTheory_FinOrbit_inv_mul_mem_of_le
import Theorems.hex_81.hex_ae.Thm_GlobalTheory_FinOrbit_isPerp_perpSib
import Theorems.hex_5a.hex_8d.Thm_GlobalTheory_FinOrbit_lamX_le_of_split
import Theorems.hex_c9.hex_1f.Thm_GlobalTheory_GenusSelfDual_exists_inv_one_add
import Theorems.hex_46.hex_8d.Thm_GlobalTheory_GenusSelfDual_exists_sub_mem_locOrder
import Theorems.hex_48.hex_c8.Thm_GlobalTheory_GenusSelfDual_finite_not_isUnit_one_add_smul
import Theorems.hex_0d.hex_90.Thm_GlobalTheory_LeastExponentCompare_conj_iff
import Theorems.hex_31.hex_05.Thm_GlobalTheory_LocalIsomAt_exists_unitary_congr_pi
import Theorems.hex_ec.hex_b0.Thm_GlobalTheory_LocalIsomAt_infinite_norm_one
import Theorems.hex_c2.hex_46.Thm_GlobalTheory_Mass_Genus_exists_globLat_eq
import Theorems.hex_b9.hex_eb.Thm_GlobalTheory_Mass_UnimodLoc_exists_basis
import Theorems.hex_13.hex_d8.Thm_GlobalTheory_Mass_UnimodLoc_exists_factor
import Theorems.hex_8c.hex_43.Thm_GlobalTheory_Mass_UnimodLoc_form_eq
import Theorems.hex_52.hex_41.Thm_GlobalTheory_Mass_UnimodLoc_mem_dualAt
import Theorems.hex_21.hex_5d.Thm_GlobalTheory_Mass_UnimodLoc_mem_locR_iff
import Theorems.hex_7e.hex_e7.Thm_GlobalTheory_PointLattice_lamX_selfDual
import Theorems.hex_32.hex_82.Thm_GlobalTheory_Published_herm_col
import Theorems.hex_99.hex_a1.Thm_GlobalTheory_SelfDualGenus_cc_mem_semiLoc
import Theorems.hex_b3.hex_fd.Thm_GlobalTheory_SelfDualGenus_herm_eq_dotProduct
import Theorems.hex_25.hex_7b.Thm_GlobalTheory_SelfDualGenus_herm_mulVec
import Theorems.hex_8a.hex_28.Thm_GlobalTheory_SelfDualGenus_locConj_locConj
import Theorems.hex_c1.hex_23.Thm_GlobalTheory_SelfDualGenus_locConj_locEmb
import Theorems.hex_a7.hex_9a.Thm_GlobalTheory_SelfDualGenus_locEmb_mem_locOrder_iff
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_SelfDualPoint_lamX_eq_globLat
import Theorems.hex_a0.hex_b8.Thm_GlobalTheory_StabRing_cT_add_rect
import Theorems.hex_0e.hex_8f.Thm_GlobalTheory_StabUnfold_exists_dual_of_anisotropic_orthogonal
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
namespace GlobalTheory.StabRing
open Formalism.UG
theorem exists_emb_block {R : Type} [CommRing R] (σ : R →+* R) {n m k : Type}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (J : Matrix n n R) (J' : Matrix m m R) (X : Matrix n k R) (U : Matrix k n R)
    (A : Matrix n m R) (A' : Matrix m n R)
    (hB : IsUnit (cT σ X * J * X)) (hXA : cT σ X * J * A = 0) (hAX : cT σ A * J * X = 0)
    (hJ : cT σ A * J * A = J') (h1 : A' * A = 1) (h2 : A' * X = 0) (h3 : U * A = 0) (h4 : U * X = 1)
    (h5 : X * U + A * A' = 1) :
    ∃ j : UJ σ J' →* UJ σ J,
      (∀ g, ((j g : GL n R) : Matrix n n R) = X * U + A * ((g : GL m R) : Matrix m m R) * A') ∧
      ∀ h : UJ σ J, ((h : GL n R) : Matrix n n R) * X = X → h ∈ j.range := by
  have hmul : ∀ g g' : Matrix m m R,
      (X * U + A * g * A') * (X * U + A * g' * A') = X * U + A * (g * g') * A' := by
    intro g g'
    calc (X * U + A * g * A') * (X * U + A * g' * A')
        = X * (U * X) * U + X * (U * A) * g' * A' + (A * g * (A' * X) * U + A * g * (A' * A) * g' * A') := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
      _ = _ := by rw [h1, h2, h3, h4]; simp [Matrix.mul_assoc]
  have hone : X * U + A * (1 : Matrix m m R) * A' = 1 := by rw [Matrix.mul_one, h5]
  have hform : ∀ g : Matrix m m R, cT σ (X * U + A * g * A') * J * (X * U + A * g * A')
      = cT σ U * (cT σ X * J * X) * U + cT σ A' * (cT σ g * J' * g) * A' := by
    intro g
    calc cT σ (X * U + A * g * A') * J * (X * U + A * g * A')
        = cT σ U * (cT σ X * J * X) * U + cT σ U * (cT σ X * J * A) * g * A'
          + (cT σ A' * cT σ g * (cT σ A * J * X) * U
            + cT σ A' * (cT σ g * (cT σ A * J * A) * g) * A') := by
          simp only [cT_add_rect, _root_.Formalism.UG.cT_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
      _ = _ := by rw [hXA, hAX, hJ]; simp
  have hJJ : cT σ U * (cT σ X * J * X) * U + cT σ A' * J' * A' = J := by
    have := hform 1
    rw [hone] at this
    simpa [_root_.Formalism.UG.cT_one] using this.symm
  let j0 : GL m R → GL n R := fun g =>
    ⟨X * U + A * (g : Matrix m m R) * A', X * U + A * ((g⁻¹ : GL m R) : Matrix m m R) * A',
      by rw [hmul, Units.mul_inv, hone], by rw [hmul, Units.inv_mul, hone]⟩
  have hmem : ∀ g : UJ σ J', j0 g ∈ UJ σ J := by
    intro g
    have hg : cT σ ((g : GL m R) : Matrix m m R) * J' * ((g : GL m R) : Matrix m m R) = J' := g.2
    change cT σ (X * U + A * ((g : GL m R) : Matrix m m R) * A') * J
      * (X * U + A * ((g : GL m R) : Matrix m m R) * A') = J
    rw [hform, hg, hJJ]
  let j : UJ σ J' →* UJ σ J :=
    { toFun := fun g => ⟨j0 g, hmem g⟩
      map_one' := by
        apply Subtype.ext; apply Units.ext
        exact hone
      map_mul' := by
        intro g g'
        apply Subtype.ext; apply Units.ext
        exact (hmul _ _).symm }
  refine ⟨j, fun g => rfl, ?_⟩
  have hXJ : cT σ X * J = cT σ X * J * X * U := by
    calc cT σ X * J = cT σ X * J * (X * U + A * A') := by rw [h5, Matrix.mul_one]
      _ = cT σ X * J * X * U + cT σ X * J * A * A' := by
        simp only [Matrix.mul_add, Matrix.mul_assoc]
      _ = _ := by rw [hXA]; simp
  have key : ∀ h : Matrix n n R, cT σ h * J * h = J → h * X = X → A * (A' * h * A) = h * A := by
    intro h hh hX
    have e1 : cT σ X * J * X * (U * h * A) = 0 := by
      calc cT σ X * J * X * (U * h * A) = (cT σ X * J * X * U) * h * A := by
            simp only [Matrix.mul_assoc]
        _ = cT σ (h * X) * J * h * A := by rw [← hXJ, hX]
        _ = cT σ X * (cT σ h * J * h) * A := by simp only [_root_.Formalism.UG.cT_mul, Matrix.mul_assoc]
        _ = 0 := by rw [hh, hXA]
    have e2 : U * h * A = 0 := by
      obtain ⟨b, hb⟩ := hB
      rw [← hb] at e1
      calc U * h * A = ((b⁻¹ : GL k R) : Matrix k k R) * (b : Matrix k k R) * (U * h * A) := by
            rw [Units.inv_mul, Matrix.one_mul]
        _ = 0 := by rw [Matrix.mul_assoc, e1, Matrix.mul_zero]
    calc A * (A' * h * A) = X * (U * h * A) + A * (A' * h * A) := by rw [e2]; simp
      _ = (X * U + A * A') * h * A := by simp only [Matrix.add_mul, Matrix.mul_assoc]
      _ = h * A := by rw [h5, Matrix.one_mul]
  intro h hX
  have hh : cT σ ((h : GL n R) : Matrix n n R) * J * ((h : GL n R) : Matrix n n R) = J := h.2
  have hh' : cT σ (((h : GL n R)⁻¹ : GL n R) : Matrix n n R) * J
      * (((h : GL n R)⁻¹ : GL n R) : Matrix n n R) = J := (h⁻¹).2
  have hX' : (((h : GL n R)⁻¹ : GL n R) : Matrix n n R) * X = X := by
    conv_lhs => rw [← hX]
    rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  have k1 := key _ hh hX
  have k2 := key _ hh' hX'
  let g : GL m R := ⟨A' * ((h : GL n R) : Matrix n n R) * A,
    A' * (((h : GL n R)⁻¹ : GL n R) : Matrix n n R) * A,
    by rw [Matrix.mul_assoc _ A, k2, Matrix.mul_assoc A', ← Matrix.mul_assoc _ _ A, Units.mul_inv,
      Matrix.one_mul, h1],
    by rw [Matrix.mul_assoc _ A, k1, Matrix.mul_assoc A', ← Matrix.mul_assoc _ _ A, Units.inv_mul,
      Matrix.one_mul, h1]⟩
  have hg : g ∈ UJ σ J' := by
    change cT σ (A' * ((h : GL n R) : Matrix n n R) * A) * J'
      * (A' * ((h : GL n R) : Matrix n n R) * A) = J'
    calc cT σ (A' * ((h : GL n R) : Matrix n n R) * A) * J' * (A' * ((h : GL n R) : Matrix n n R) * A)
        = cT σ (A * (A' * ((h : GL n R) : Matrix n n R) * A)) * J
          * (A * (A' * ((h : GL n R) : Matrix n n R) * A)) := by
          rw [cT_mul σ A, ← hJ]; simp only [Matrix.mul_assoc]
      _ = cT σ A * (cT σ ((h : GL n R) : Matrix n n R) * J * ((h : GL n R) : Matrix n n R)) * A := by
          rw [k1]; simp only [_root_.Formalism.UG.cT_mul, Matrix.mul_assoc]
      _ = J' := by rw [hh, hJ]
  refine ⟨⟨g, hg⟩, ?_⟩
  apply Subtype.ext; apply Units.ext
  change X * U + A * (A' * ((h : GL n R) : Matrix n n R) * A) * A' = ((h : GL n R) : Matrix n n R)
  rw [k1]
  calc X * U + ((h : GL n R) : Matrix n n R) * A * A'
      = ((h : GL n R) : Matrix n n R) * X * U + ((h : GL n R) : Matrix n n R) * A * A' := by rw [hX]
    _ = ((h : GL n R) : Matrix n n R) * (X * U + A * A') := by
      simp only [Matrix.mul_add, Matrix.mul_assoc]
    _ = _ := by rw [h5, Matrix.mul_one]
end GlobalTheory.StabRing
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
namespace GlobalTheory.StabRing
open Formalism.UG
theorem exists_emb : ∀ (R : Type) [CommRing R] (σ : R →+* R) (n m : ℕ) (J : Matrix (Fin n) (Fin n) R) (J' : Matrix (Fin m) (Fin m) R) (x u : Fin n → R) (A : Matrix (Fin n) (Fin m) R) (A' : Matrix (Fin m) (Fin n) R), IsUnit ((fun i => σ (x i)) ⬝ᵥ (J *ᵥ x)) → (fun i => σ (x i)) ᵥ* (J * A) = 0 → Formalism.UG.cT σ A *ᵥ (J *ᵥ x) = 0 → Formalism.UG.cT σ A * J * A = J' → A' * A = 1 → A' *ᵥ x = 0 → u ᵥ* A = 0 → u ⬝ᵥ x = 1 → vecMulVec x u + A * A' = 1 → ∃ j : Formalism.UG.UJ σ J' →* Formalism.UG.UJ σ J, (∀ g, ((j g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = vecMulVec x u + A * ((g : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) * A') ∧ ∀ h : Formalism.UG.UJ σ J, ((h : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) *ᵥ x = x → h ∈ j.range := by
  intro R _ σ n m J J' x u A A' hB hXA hAX hJ h1 h2 h3 h4 h5
  have hc : cT σ (replicateCol Unit x) = replicateRow Unit (fun i => σ (x i)) := by
    ext i j; simp [cT]
  rw [vecMulVec_eq Unit] at h5 ⊢
  obtain ⟨j, hj1, hj2⟩ := exists_emb_block σ J J' (replicateCol Unit x) (replicateRow Unit u) A A'
    (by
      rw [hc, Matrix.mul_assoc, ← replicateCol_mulVec, replicateRow_mul_replicateCol,
        Matrix.isUnit_iff_isUnit_det]
      simpa using hB)
    (by rw [hc, Matrix.mul_assoc, ← replicateRow_vecMul, hXA]; simp)
    (by rw [Matrix.mul_assoc, ← replicateCol_mulVec, ← replicateCol_mulVec, hAX]; simp)
    hJ h1
    (by rw [← replicateCol_mulVec, h2]; simp)
    (by rw [← replicateRow_vecMul, h3]; simp)
    (by rw [replicateRow_mul_replicateCol, h4]; ext i j; simp)
    h5
  exact ⟨j, hj1, fun h hx => hj2 h (by rw [← replicateCol_mulVec, hx])⟩
end GlobalTheory.StabRing
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_unitary_orthogonal_embedding_stabilizer : ∀ (R : Type) [CommRing R] (σ : R →+* R) (n m : ℕ) (J : Matrix (Fin n) (Fin n) R) (J' : Matrix (Fin m) (Fin m) R) (x u : Fin n → R) (A : Matrix (Fin n) (Fin m) R) (A' : Matrix (Fin m) (Fin n) R), IsUnit ((fun i => σ (x i)) ⬝ᵥ (J *ᵥ x)) → (fun i => σ (x i)) ᵥ* (J * A) = 0 → Formalism.UG.cT σ A *ᵥ (J *ᵥ x) = 0 → Formalism.UG.cT σ A * J * A = J' → A' * A = 1 → A' *ᵥ x = 0 → u ᵥ* A = 0 → u ⬝ᵥ x = 1 → vecMulVec x u + A * A' = 1 → ∃ j : Formalism.UG.UJ σ J' →* Formalism.UG.UJ σ J, (∀ g, ((j g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = vecMulVec x u + A * ((g : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) * A') ∧ ∀ h : Formalism.UG.UJ σ J, ((h : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) *ᵥ x = x → h ∈ j.range := by
  first | exact @GlobalTheory.StabRing.exists_emb | exact GlobalTheory.StabRing.exists_emb | (intros; apply GlobalTheory.StabRing.exists_emb <;> assumption)
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
namespace GlobalTheory.StabUnfold
theorem exists_stab_emb_baseChange {E R : Type} [Field E] [StarRing E] [CommRing R] (φ : E →+* R)
    (σ : R →+* R) (hσ : ∀ a, σ (φ a) = φ (star a)) {n m : ℕ} (J : Matrix (Fin n) (Fin n) E)
    (J' : Matrix (Fin m) (Fin m) E) (x : Fin n → E) (A : Matrix (Fin n) (Fin m) E)
    (hn : m + 1 = n) (hJ : Jᴴ = J) (hd : J'.det ≠ 0) (hx : star x ⬝ᵥ (J *ᵥ x) ≠ 0)
    (hxA : star x ᵥ* (J * A) = 0) (hA : Aᴴ * J * A = J') :
    ∃ j : Formalism.UG.UJ σ (J'.map φ) →* Formalism.UG.UJ σ (J.map φ),
      (∀ g, ((j g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) *ᵥ (fun i => φ (x i)) = (fun i => φ (x i)) ∧
        ((j g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) * A.map φ =
          A.map φ * ((g : GL (Fin m) R) : Matrix (Fin m) (Fin m) R)) ∧
      ∀ h : Formalism.UG.UJ σ (J.map φ),
        ((h : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) *ᵥ (fun i => φ (x i)) = (fun i => φ (x i)) →
          h ∈ j.range := by
  obtain ⟨u, A', h1, h2, h3, h4, h5, h6⟩ := exists_dual_of_anisotropic_orthogonal E n m J J' x A hn hJ hd hx hxA hA
  have hsx : (fun i => σ (φ (x i))) = φ ∘ star x := by
    funext i; simp [hσ]
  have hcT : Formalism.UG.cT σ (A.map φ) = (Aᴴ).map φ := by
    ext i j; simp [Formalism.UG.cT, hσ]
  have mv : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) E) (v : Fin b → E),
      M.map φ *ᵥ (φ ∘ v) = φ ∘ (M *ᵥ v) := by
    intro a b M v; funext i; exact (RingHom.map_mulVec φ M v i).symm
  have vm : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) E) (v : Fin a → E),
      (φ ∘ v) ᵥ* M.map φ = φ ∘ (v ᵥ* M) := by
    intro a b M v; funext i; exact (RingHom.map_vecMul φ M v i).symm
  have z : ∀ {a : ℕ}, φ ∘ (0 : Fin a → E) = 0 := by
    intro a; funext i; simp
  have k1 : A'.map φ * A.map φ = 1 := by
    rw [← Matrix.map_mul, h1, Matrix.map_one φ (map_zero φ) (map_one φ)]
  have k2 : A'.map φ *ᵥ (φ ∘ x) = 0 := by rw [mv, h2, z]
  have k3 : (φ ∘ u) ᵥ* A.map φ = 0 := by rw [vm, h3, z]
  have k4 : (φ ∘ u) ⬝ᵥ (φ ∘ x) = 1 := by rw [← RingHom.map_dotProduct, h4, map_one]
  have k5 : vecMulVec (φ ∘ x) (φ ∘ u) + A.map φ * A'.map φ = 1 := by
    rw [← Matrix.map_one φ (map_zero φ) (map_one φ), ← h5, ← Matrix.map_mul]
    ext i j; simp [vecMulVec_apply, Matrix.mul_apply]
  obtain ⟨j, hj, hr⟩ := GlobalTheory.T.exists_unitary_orthogonal_embedding_stabilizer R σ n m (J.map φ) (J'.map φ) (φ ∘ x) (φ ∘ u) (A.map φ) (A'.map φ)
    (by
      change IsUnit ((fun i => σ (φ (x i))) ⬝ᵥ _)
      rw [hsx, mv, ← RingHom.map_dotProduct]
      exact (IsUnit.mk0 _ hx).map φ)
    (by
      change (fun i => σ (φ (x i))) ᵥ* _ = 0
      rw [hsx, ← Matrix.map_mul, vm, hxA, z])
    (by rw [hcT, mv, mv, h6, z])
    (by rw [hcT, ← Matrix.map_mul, ← Matrix.map_mul, hA])
    k1 k2 k3 k4 k5
  refine ⟨j, fun g => ⟨?_, ?_⟩, hr⟩
  · change _ *ᵥ (φ ∘ x) = φ ∘ x
    rw [hj, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, k2, Matrix.mulVec_zero, add_zero,
      Matrix.vecMulVec_mulVec, k4]
    simp
  · rw [hj, Matrix.add_mul, Matrix.mul_assoc, k1, Matrix.mul_one, Matrix.vecMulVec_mul, k3]
    ext a b; simp [vecMulVec_apply]
end GlobalTheory.StabUnfold
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
namespace GlobalTheory.StabUnfold
theorem exists_finEmb : ∀ (I : AutInst) (D : Sib I) (s : Bool) (x : Fin I.n → I.E) (A : Matrix (Fin I.n) (Fin D.n) I.E) (xf : I.Gf), IsPerp D s x A xf → ∃ jf : D.inst.Gf →* I.Gf, IsFinEmb D x A jf ∧ ∀ h : I.Gf, I.fmat h *ᵥ afVec I x = afVec I x → h ∈ jf.range := by
  intro I D s x A xf h
  obtain ⟨hn, hx, hxA, hA, -, -⟩ := h
  have hσ : ∀ a : I.E, Formalism.UG.sigR I.cm.sig (Af I.F) (Formalism.UG.inclE (F := I.F) (Af I.F) a) =
      Formalism.UG.inclE (F := I.F) (Af I.F) (star a) := by
    intro a
    have : I.cm.sig a = star a := rfl
    simp [Formalism.UG.sigR, Formalism.UG.inclE, this]
  have hx' : star x ⬝ᵥ (I.J *ᵥ x) ≠ 0 := by
    rw [hx]; cases s <;> simp [sgn]
  exact exists_stab_emb_baseChange (Formalism.UG.inclE (F := I.F) (Af I.F)) (Formalism.UG.sigR I.cm.sig (Af I.F)) hσ
    I.J D.J x A hn I.J_herm D.J_det hx' hxA hA
end GlobalTheory.StabUnfold
end
section
open Matrix IsLocalRing
namespace GlobalTheory.UnramifiedHermitian
section Diagonal
variable {R : Type*} [CommRing R] (c : R →+* R) {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι]
end Diagonal
end GlobalTheory.UnramifiedHermitian
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.HermitianLatticesTheory
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.SelfDualGenus GlobalTheory.GenusSelfDual GlobalTheory.LocalIsomAt
namespace GlobalTheory.Mass.UnimodLoc
section Mat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
theorem exists_unitary [Algebra.Unramified (𝓞 (maximalRealSubfield E)) (𝓞 E)]
    {A N A' N' : Matrix (Fin n) (Fin n) E} (hA : ∀ a b, cc (A a b) = A b a) (hA' : ∀ a b, cc (A' a b) = A' b a)
    (h1 : ∀ i j, A i j ∈ semiLoc v) (h2 : ∀ i j, N i j ∈ semiLoc v) (hAN : A * N = 1)
    (h1' : ∀ i j, A' i j ∈ semiLoc v) (h2' : ∀ i j, N' i j ∈ semiLoc v) (hAN' : A' * N' = 1)
    (T : GL (Fin n) E) (hT : A' = T.1ᵀ * A * T.1.map cc) :
    ∃ γ : Matrix (Fin n) (Fin n) E, γᵀ * A * γ.map cc = A ∧ ∀ i j, ((T⁻¹).1 * γ) i j ∈ semiLoc v := by
  obtain ⟨P, hP, hPi, hPA⟩ := exists_factor v hA h1 h2 hAN
  obtain ⟨Q, hQ, hQi, hQA⟩ := exists_factor v hA' h1' h2' hAN'
  have hd : A.det ≠ 0 := (Matrix.isUnit_det_of_right_inverse hAN).ne_zero
  obtain ⟨p, hp0, hp⟩ : ∃ p : ℕ, 0 < p ∧ (p : 𝓞 (maximalRealSubfield E)) ∈ v.asIdeal :=
    ⟨Ideal.absNorm v.asIdeal, Nat.pos_of_ne_zero (fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)), Ideal.absNorm_mem _⟩
  let T' : GL (Fin n) (LocAlg v) := Matrix.GeneralLinearGroup.map (locEmb v) T
  have hT' : T'.1ᵀ * A.map (locEmb v) * T'.1.map (locConj v) = Q.1ᵀ * 1 * Q.1.map (locConj v) := by
    rw [Matrix.mul_one, ← hQA, hT, Matrix.map_mul, Matrix.map_mul]
    rfl
  let u : GL (Fin n) (LocAlg v) := T' * Q⁻¹ * P
  have hu : u.1ᵀ * A.map (locEmb v) * u.1.map (locConj v) = A.map (locEmb v) := by
    have e : (T' * Q⁻¹).1ᵀ * A.map (locEmb v) * (T' * Q⁻¹).1.map (locConj v) = 1 := by
      rw [Units.val_mul, UnramifiedHermitian.congr_mul, hT', ← UnramifiedHermitian.congr_mul, Units.mul_inv]
      simp
    rw [Units.val_mul, UnramifiedHermitian.congr_mul, e, Matrix.mul_one, ← hPA]
  haveI : IsArtinianRing (LocAlg v) := IsArtinianRing.of_finite (v.adicCompletion (maximalRealSubfield E)) _
  obtain ⟨lam, hlam, hlu⟩ := (infinite_norm_one E).exists_notMem_finite
    (finite_not_isUnit_one_add_smul (locEmb v) u.1)
  obtain ⟨γ, hγ, hγX⟩ := exists_unitary_congr_pi (T := Unit) (A := fun _ => LocAlg v) (fun _ => locEmb v)
    (IsCMField.complexConj E : E →+* E) (fun _ => locConj v) (fun _ => locConj_locEmb v)
    (IsCMField.complexConj_apply_apply E) (fun _ => locConj_locConj v) A
    (Matrix.ext fun a b => hA b a) hd (fun _ => (locOrder v).toSubring) (fun _ z => locConj_mem v)
    (fun z => by
      obtain ⟨x, hx⟩ := exists_sub_mem_locOrder ({v} : Finset _)
        (fun w => (Finset.mem_singleton.1 w.2).symm ▸ z ())
      exact ⟨x, fun _ => hx ⟨v, Finset.mem_singleton_self v⟩⟩)
    (fun x => by
      obtain ⟨k, s, hk, hx⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ E).2
        (Algebra.IsAlgebraic.isAlgebraic x)).exists_nsmul_eq (𝓞 E)
      exact ⟨k, Nat.pos_of_ne_zero hk, fun _ => by rw [← map_nsmul, hx]; exact locEmb_mem_locOrder v s⟩)
    p hp0 (fun _ => exists_inv_one_add v hp) (fun _ => u) (fun _ => T') (fun _ => hu) lam hlam
    (fun _ => not_not.1 hlu)
  refine ⟨γ, hγ, fun i j => (locEmb_mem_locOrder_iff v _).1 ?_⟩
  have h3 : (T'⁻¹).1 * (γ.map (locEmb v) * (u⁻¹).1) * T'.1 ∈ (locOrder v).toSubring.matrix := hγX ()
  have h4 := mul_mem (mul_mem h3 hQi) hP
  have e : (T'⁻¹).1 * (γ.map (locEmb v) * (u⁻¹).1) * T'.1 * (Q⁻¹).1 * P.1 = ((T⁻¹).1 * γ).map (locEmb v) := by
    have e1 : (u⁻¹).1 * (T'.1 * (Q⁻¹).1 * P.1) = 1 := Units.inv_mul u
    have e2 : (T'⁻¹).1 = (T⁻¹).1.map (locEmb v) := rfl
    rw [Matrix.map_mul, ← e2]
    calc _ = (T'⁻¹).1 * γ.map (locEmb v) * ((u⁻¹).1 * (T'.1 * (Q⁻¹).1 * P.1)) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [e1, Matrix.mul_one]
  rw [e] at h4
  exact h4 i j
end Mat
end GlobalTheory.Mass.UnimodLoc
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.HermitianLatticesTheory
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.SelfDualGenus GlobalTheory.GenusSelfDual GlobalTheory.LocalIsomAt
namespace GlobalTheory.Mass.UnimodLoc
section Lat
variable {K V : Type} [Field K] [NumberField K] [IsCMField K] [StarRing K] (hst : ∀ x : K, star x = cc x)
  (v : HeightOneSpectrum (𝓞 (maximalRealSubfield K))) {P : Ideal (𝓞 K)} (hP : P.IsPrime)
  (hPv : P.comap (algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K)) = v.asIdeal)
include hst hP hPv
variable [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
omit [FiniteDimensional K V]
theorem gram (h : V →ₗ⋆[K] V →ₗ[K] K) (hn : h.Nondegenerate) {n : ℕ} (b : Module.Basis (Fin n) K V)
    (L : Submodule (𝓞 K) V) (hb : ∀ x, x ∈ loc (K := K) P L ↔ ∀ i, b.repr x i ∈ semiLoc v)
    (hu : IsUnimodularAt h P L) :
    (∀ i j, h (b j) (b i) ∈ semiLoc v) ∧ ∃ N : Matrix (Fin n) (Fin n) K, (∀ i j, N i j ∈ semiLoc v) ∧
      (Matrix.of fun i j => h (b j) (b i)) * N = 1 := by
  have hm : ∀ x, x ∈ loc (K := K) P L ↔ ∀ y ∈ loc (K := K) P L, h y x ∈ semiLoc v := fun x => by
    conv_lhs => rw [← hu, mem_dualAt]
    simp only [mem_locR_iff hst v hP hPv]
  have hbi : ∀ i, b i ∈ loc (K := K) P L := fun i => (hb _).2 fun j => by
    rw [b.repr_self, Finsupp.single_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  refine ⟨fun i j => (hm _).1 (hbi i) _ (hbi j), ?_⟩
  set A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => h (b j) (b i) with hA
  have hd : A.det ≠ 0 := fun h0 => by
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    refine hc0 (b.equivFun.symm.map_eq_zero_iff.1 (hn.2 _ fun y => ?_))
    rw [form_eq hst h b, ← hA, LinearEquiv.apply_symm_apply, herm_eq_dotProduct, hc, zero_dotProduct]
  refine ⟨A⁻¹, fun i j => ?_, Matrix.mul_nonsing_inv _ hd.isUnit⟩
  have := (hb _).1 ((hm (b.equivFun.symm (Pi.single i 1 ᵥ* A⁻¹))).2 fun y hy => by
    rw [form_eq hst h b, ← hA, LinearEquiv.apply_symm_apply, herm_eq_dotProduct, Matrix.vecMul_vecMul,
      Matrix.nonsing_inv_mul _ hd.isUnit, Matrix.vecMul_one, single_dotProduct, one_mul]
    exact cc_mem_semiLoc v ((hb y).1 hy i)) j
  rw [← b.equivFun_apply, LinearEquiv.apply_symm_apply] at this
  simpa using this
end Lat
end GlobalTheory.Mass.UnimodLoc
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.HermitianLatticesTheory
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.SelfDualGenus GlobalTheory.GenusSelfDual GlobalTheory.LocalIsomAt
namespace GlobalTheory.Mass.UnimodLoc
section Lat
variable {K V : Type} [Field K] [NumberField K] [IsCMField K] [StarRing K] (hst : ∀ x : K, star x = cc x)
  (v : HeightOneSpectrum (𝓞 (maximalRealSubfield K))) {P : Ideal (𝓞 K)} (hP : P.IsPrime)
  (hPv : P.comap (algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K)) = v.asIdeal)
include hst hP hPv
variable [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
theorem exists_isom [Algebra.Unramified (𝓞 (maximalRealSubfield K)) (𝓞 K)]
    (h : V →ₗ⋆[K] V →ₗ[K] K) (hs : h.IsSymm) (hn : h.Nondegenerate) (L L' : Submodule (𝓞 K) V)
    (hL : Submodule.IsLattice K L) (hL' : Submodule.IsLattice K L')
    (hu : IsUnimodularAt h P L) (hu' : IsUnimodularAt h P L') :
    ∃ g ∈ isom h, gmap g (loc (K := K) P L) = loc (K := K) P L' := by
  obtain ⟨b, hb⟩ := exists_basis hst v hP hPv L hL
  obtain ⟨b', hb'⟩ := exists_basis hst v hP hPv L' hL'
  obtain ⟨h1, N, h2, hN⟩ := gram hst v hP hPv h hn b L hb hu
  obtain ⟨h1', N', h2', hN'⟩ := gram hst v hP hPv h hn b' L' hb' hu'
  let T : GL (Fin (Module.finrank K V)) K :=
    ⟨b.toMatrix b', b'.toMatrix b, b.toMatrix_mul_toMatrix_flip b', b'.toMatrix_mul_toMatrix_flip b⟩
  obtain ⟨γ, hγ, hγT⟩ := exists_unitary v (A := Matrix.of fun i j => h (b j) (b i))
    (A' := Matrix.of fun i j => h (b' j) (b' i)) (fun i j => (hst _).symm.trans (hs.eq _ _))
    (fun i j => (hst _).symm.trans (hs.eq _ _)) h1 h2 hN h1' h2' hN' T (by
      ext i j
      rw [← Published.herm_col, Matrix.of_apply, form_eq hst h b]
      rfl)
  have hγd : γ.det ≠ 0 := fun h0 => by
    have := congrArg Matrix.det hγ
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul] at this
    exact (Matrix.isUnit_det_of_right_inverse hN).ne_zero this.symm
  let g : V ≃ₗ[K] V := (b.equivFun.trans
    (Matrix.toLinearEquiv' γ (Matrix.invertibleOfIsUnitDet γ hγd.isUnit))).trans b.equivFun.symm
  have hg : ∀ x, b.equivFun (g x) = γ *ᵥ b.equivFun x := fun x => b.equivFun.apply_symm_apply _
  have hgi : ∀ x y, h (g x) (g y) = h x y := fun x y => by
    rw [form_eq hst h b, form_eq hst h b y x, hg, hg, herm_mulVec, hγ]
  have hle : ∀ x ∈ loc (K := K) P L, g x ∈ loc (K := K) P L' := fun x hx => (hb' _).2 fun i => by
    have e : b'.repr (g x) i = ((b'.toMatrix b * γ) *ᵥ b.equivFun x) i := by
      rw [← Matrix.mulVec_mulVec, ← hg]
      exact (congrFun (b.toMatrix_mulVec_repr b' (g x)) i).symm
    rw [e, Matrix.mulVec, dotProduct]
    exact Subalgebra.sum_mem _ fun j _ => mul_mem (hγT i j) ((hb x).1 hx j)
  refine ⟨g, hgi, le_antisymm ?_ fun z hz => ⟨g.symm z, ?_, g.apply_symm_apply z⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hle x hx
  · rw [← hu, SetLike.mem_coe, mem_dualAt]
    intro y hy
    rw [← hgi, g.apply_symm_apply]
    rw [← hu', mem_dualAt] at hz
    exact hz _ (hle y hy)
end Lat
end GlobalTheory.Mass.UnimodLoc
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.HermitianLatticesTheory
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.SelfDualGenus GlobalTheory.GenusSelfDual GlobalTheory.LocalIsomAt
namespace GlobalTheory.Mass.UnimodLoc
theorem exists_isom_of_isUnimodularAt : ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (h : V →ₗ⋆[K] V →ₗ[K] K), IsCMUnram K → h.IsSymm → h.Nondegenerate → ∀ (L L' : Submodule (𝓞 K) V), Submodule.IsLattice K L → Submodule.IsLattice K L' → ∀ P : Ideal (𝓞 K), P.IsMaximal → IsUnimodularAt h P L → IsUnimodularAt h P L' → ∃ g ∈ isom h, gmap g (loc (K := K) P L) = loc (K := K) P L' := by
  intro K V _ _ _ _ _ _ _ _ h hc hs hn L L' hL hL' P hP hu hu'
  obtain ⟨_, hst⟩ := (GlobalTheory.LeastExponentCompare.conj_iff K star).1 ⟨hc.2.1, by
    obtain ⟨θ, t, e1, e2⟩ := hc.2.2 P hP
    refine ⟨algebraMap (𝓞 K) K θ, fun e => e2 ?_⟩
    rw [show t = θ from RingOfIntegers.ext (e1.trans e), sub_self]
    exact zero_mem _⟩
  have hst' : ∀ x : K, star x = cc x := congrFun hst
  haveI := Formalism.L2.Pj.unramBridge_holds K fun Q hQ => by
    obtain ⟨θ, t, e1, e2⟩ := hc.2.2 Q hQ
    refine ⟨θ, ?_⟩
    have : RingOfIntegers.mapRingEquiv (IsCMField.complexConj K : K ≃+* K) θ = t :=
      RingOfIntegers.ext (e1.trans (hst' _)).symm
    rwa [this]
  let w : HeightOneSpectrum (𝓞 K) :=
    ⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField K)⟩
  exact exists_isom hst' (w.under (𝓞 (maximalRealSubfield K))) hP.isPrime rfl h hs hn L L' hL hL' hu hu'
end GlobalTheory.Mass.UnimodLoc
end
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
namespace GlobalTheory.SelfDualPoint
open Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.CS
theorem mem_genus {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (h : V →ₗ⋆[K] V →ₗ[K] K)
    (hK : IsCMUnram K) (hs : h.IsSymm) (hn : h.Nondegenerate) {L L' : Submodule (𝓞 K) V}
    (hL : Submodule.IsLattice K L) (hL' : Submodule.IsLattice K L') (hd : dual h L = L) (hd' : dual h L' = L') :
    L' ∈ genus h L := by
  have hstar : ∀ r : 𝓞 K, star (algebraMap (𝓞 K) K r) ∈ Set.range (algebraMap (𝓞 K) K) :=
    fun r => ⟨RingOfIntegers.mapRingHom (starRingEnd K) r, rfl⟩
  have key : ∀ M : Submodule (𝓞 K) V, M.FG → dual h M = M → ∀ P : Ideal (𝓞 K), P.IsPrime →
      IsUnimodularAt h P M := fun M hM hdM P hP => by
    have a := (locDual (𝓞 K) K V h hs hstar M hM).1 P hP
    have b := a.2.trans a.1.symm
    rwa [hdM] at b
  exact ⟨hL', fun P hP => GlobalTheory.Mass.UnimodLoc.exists_isom_of_isUnimodularAt K V h hK hs hn L L' hL hL' P hP
    (key L hL.fg hd P hP.isPrime) (key L' hL'.fg hd' P hP.isPrime)⟩
end GlobalTheory.SelfDualPoint
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
namespace GlobalTheory.SelfDualPoint
open Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.CS
theorem exists_lamX_eq : ∀ (I : AutInst) (Λ : Submodule (𝓞 I.E) (Fin I.n → I.E)), Submodule.IsLattice I.E Λ → (∀ x, x ∈ Λ ↔ ∀ y ∈ Λ, Formalism.UG.hform (starRingEnd I.E) I.J y x ∈ (algebraMap (𝓞 I.E) I.E).range) → ∃ xf : I.Gf, lamX I (1, xf) = Λ := by
  intro I Λ hΛ hd
  have hs : ∀ e, (I.cm.sig : I.E →+* I.E) ((I.cm.sig : I.E →+* I.E) e) = e := fun e => star_star e
  have hfix : ∀ e : I.E, I.cm.sig e = e → ∃ a : I.F, algebraMap I.F I.E a = e := fun e he => (I.cm.fixed e).1 he
  let h : (Fin I.n → I.E) →ₗ⋆[I.E] (Fin I.n → I.E) →ₗ[I.E] I.E := formJ (I.cm.sig : I.E →+* I.E) hs I.J 1
  obtain ⟨hsym, hap⟩ := Formalism.UG.P.hermitian_form_symmetry_holds I.E _ hs (Fin I.n) I.J 1 (map_one _) I.J_herm
  replace hsym : h.IsSymm := hsym
  replace hap : ∀ x y, h x y = hform (starRingEnd I.E) I.J x y := fun x y => (hap x y).trans (one_mul _)
  have hr : ∀ y, (∀ x, h x y = 0) → y = 0 := fun y hy => by
    refine Matrix.eq_zero_of_mulVec_eq_zero I.J_det (funext fun i => ?_)
    have := hy (Pi.single i 1)
    rw [hap, hform, Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)] at this
    simpa [Matrix.mulVec, dotProduct] using this
  have hn : h.Nondegenerate := ⟨fun x hx => hr x fun y => by rw [← hsym.eq, hx, map_zero], hr⟩
  have hdual : ∀ M : Submodule (𝓞 I.E) (Fin I.n → I.E),
      (∀ x, x ∈ M ↔ ∀ y ∈ M, hform (starRingEnd I.E) I.J y x ∈ (algebraMap (𝓞 I.E) I.E).range) →
      dual h M = M := fun M hM => by
    ext x
    rw [dualBasic_mem_dual, hM x]
    simp only [hap, Submodule.mem_one, RingHom.mem_range]
  obtain ⟨g, hg, e⟩ := GlobalTheory.Mass.Genus.exists_globLat_eq (J := I.J) hs hfix (Module.Finite.iff_fg.2 I.L_fg)
    I.L_span Λ (mem_genus h I.cm.cmUnram hsym hn ⟨I.L_fg, I.L_span⟩ hΛ (hdual _ I.L_dual) (hdual _ hd))
  exact ⟨⟨g, hg⟩, (lamX_eq_globLat I _).trans e⟩
end GlobalTheory.SelfDualPoint
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_finiteAdelicPoint_lattice_eq_selfDual : ∀ (I : AutInst) (Λ : Submodule (𝓞 I.E) (Fin I.n → I.E)), Submodule.IsLattice I.E Λ → (∀ x, x ∈ Λ ↔ ∀ y ∈ Λ, Formalism.UG.hform (starRingEnd I.E) I.J y x ∈ (algebraMap (𝓞 I.E) I.E).range) → ∃ xf : I.Gf, lamX I (1, xf) = Λ := by
  first | exact @GlobalTheory.SelfDualPoint.exists_lamX_eq | exact GlobalTheory.SelfDualPoint.exists_lamX_eq | (intros; apply GlobalTheory.SelfDualPoint.exists_lamX_eq <;> assumption)
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.FinOrbit
variable (I : AutInst) (s : Bool) (x : Fin I.n → I.E) {m : ℕ} (A : Matrix (Fin I.n) (Fin m) I.E)
theorem exists_of_split (D : Sib I) (A : Matrix (Fin I.n) (Fin D.n) I.E) (xf : I.Gf) (hP : IsPerp D s x A xf)
    (Λ : Submodule (𝓞 I.E) (Fin D.n → I.E)) (hfg : Λ.FG)
    (hsp : Submodule.span I.E (Λ : Set (Fin D.n → I.E)) = ⊤)
    (hdual : ∀ w, w ∈ Λ ↔ ∀ v ∈ Λ, Formalism.UG.hform (starRingEnd I.E) D.J v w ∈ (algebraMap (𝓞 I.E) I.E).range)
    (g : I.Gf) (hg : ∀ y ∈ lamX I (1, g), ∃ a : 𝓞 I.E, ∃ w ∈ Λ, y = a • x + A *ᵥ w) :
    ∃ h : I.Gf, I.fmat h *ᵥ afVec I x = afVec I x ∧ ∃ k ∈ I.Kset, g = h * xf * k := by

  obtain ⟨c, hc⟩ := GlobalTheory.T.exists_finiteAdelicPoint_lattice_eq_selfDual D.inst Λ ⟨hfg, hsp⟩ hdual
  obtain ⟨jf, hj, -⟩ := exists_finEmb I D s x A xf hP

  have hle : lamX I (1, g) ≤ lamX I (1, jf c * xf) := by
    intro y hy
    obtain ⟨a, w, hw, rfl⟩ := hg y hy
    have hw' : w ∈ lamX D.inst (1, c) := by rw [hc]; exact hw
    obtain ⟨h1, h2⟩ := lamX_le_of_split I s x D A xf hP jf hj c w hw'
    exact Submodule.add_mem _ (Submodule.smul_mem _ a h1) h2
  exact ⟨jf c, (hj c).1, _, inv_mul_mem_of_le I (jf c * xf) g hle, (mul_inv_cancel_left _ _).symm⟩
end GlobalTheory.FinOrbit
end
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.FinOrbit
end GlobalTheory.FinOrbit
end
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.FinOrbit
end GlobalTheory.FinOrbit
end
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.FinOrbit
variable (I : AutInst) (s : Bool) (x : Fin I.n → I.E) {m : ℕ} (A : Matrix (Fin I.n) (Fin m) I.E)
end GlobalTheory.FinOrbit
end
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
namespace GlobalTheory.StabUnfold
private theorem hform_eq_star_dotProduct (I : AutInst) (x y : Fin I.n → I.E) :
    Formalism.UG.hform (starRingEnd I.E) I.J x y = star x ⬝ᵥ (I.J *ᵥ y) := by
  change (∑ i, ∑ j, star (x i) * I.J i j * y j) = _
  simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
end GlobalTheory.StabUnfold
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
namespace GlobalTheory.StabUnfold
theorem IsPerp.exists_split {I : AutInst} {D : Sib I} {s : Bool} {x : Fin I.n → I.E}
    {A : Matrix (Fin I.n) (Fin D.n) I.E} {xf : I.Gf} (h : IsPerp D s x A xf) {y : Fin I.n → I.E}
    (hy : y ∈ lamX I (1, xf)) : ∃ a : 𝓞 I.E, ∃ w ∈ D.L, y = a • x + A *ᵥ w := by
  obtain ⟨hn, hβ, hxA, hAJ, hx, hL⟩ := h
  have hJ : I.Jᴴ = I.J := by
    rw [← (show Formalism.UG.cT (starRingEnd I.E) I.J = I.Jᴴ by ext i j; rfl)]
    exact I.J_herm
  have hsq : sgn I.E s * sgn I.E s = 1 := by cases s <;> simp [sgn]
  have hβ0 : star x ⬝ᵥ (I.J *ᵥ x) ≠ 0 := by
    intro h0
    rw [hβ] at h0
    rw [h0, zero_mul] at hsq
    exact zero_ne_one hsq
  obtain ⟨u, A', -, -, -, -, hres, -⟩ :=
    exists_dual_of_anisotropic_orthogonal I.E I.n D.n I.J D.J x A hn hJ D.J_det hβ0 hxA hAJ

  have hdec : y = (u ⬝ᵥ y) • x + A *ᵥ (A' *ᵥ y) := by
    have h1 : (vecMulVec x u + A * A') *ᵥ y = y := by rw [hres, one_mulVec]
    rw [add_mulVec, ← mulVec_mulVec] at h1
    refine h1.symm.trans ?_
    congr 1
    funext i
    simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring

  have hpair : ∀ (c : I.E) (w : Fin D.n → I.E), y = c • x + A *ᵥ w →
      star x ⬝ᵥ (I.J *ᵥ y) = c * sgn I.E s := by
    intro c w e
    rw [e, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul, hβ, mulVec_mulVec,
      dotProduct_mulVec, hxA, zero_dotProduct, add_zero]
  have hcoef : u ⬝ᵥ y = sgn I.E s * Formalism.UG.hform (starRingEnd I.E) I.J x y := by
    rw [hform_eq_star_dotProduct, hpair _ _ hdec]
    linear_combination (-(u ⬝ᵥ y)) * hsq
  have hint : Formalism.UG.hform (starRingEnd I.E) I.J x y ∈ (algebraMap (𝓞 I.E) I.E).range :=
    (((GlobalTheory.PointLattice.lamX_selfDual I (1, xf)).2.2.2.1 y).mp hy) x hx
  have hsgn : sgn I.E s ∈ (algebraMap (𝓞 I.E) I.E).range := by
    cases s
    · exact ⟨-1, by simp [sgn]⟩
    · exact ⟨1, by simp [sgn]⟩
  obtain ⟨a, ha⟩ := Subring.mul_mem _ hsgn hint
  have hca : (u ⬝ᵥ y) • x = a • x := by rw [hcoef, ← ha, algebraMap_smul]
  refine ⟨a, A' *ᵥ y, (hL _).mpr ?_, ?_⟩
  · have e : A *ᵥ (A' *ᵥ y) = y - a • x := by
      rw [← hca]
      exact eq_sub_of_add_eq' hdec.symm
    rw [e]
    exact Submodule.sub_mem _ hy (Submodule.smul_mem _ a hx)
  · rw [← hca]
    exact hdec
end GlobalTheory.StabUnfold
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.FinOrbit
variable (I : AutInst) (s : Bool) (x : Fin I.n → I.E) {m : ℕ} (A : Matrix (Fin I.n) (Fin m) I.E)
theorem exists_stab_mul_level : ∀ (I : AutInst) (s : Bool) (x : Fin I.n → I.E) (xf g : I.Gf), star x ⬝ᵥ (I.J *ᵥ x) = sgn I.E s → x ∈ lamX I (1, xf) → x ∈ lamX I (1, g) → ∃ h : I.Gf, (I.fmat h *ᵥ fun i => Formalism.UG.inclE (F := I.F) (Af I.F) (x i)) = (fun i => Formalism.UG.inclE (F := I.F) (Af I.F) (x i)) ∧ ∃ k ∈ I.Kset, g = h * xf * k := by
  intro I s x xf g hx hxf hxg
  have hs : sgn I.E s ≠ 0 := by cases s <;> simp [sgn]
  have hx0 : star x ⬝ᵥ (I.J *ᵥ x) ≠ 0 := by rw [hx]; exact hs
  obtain ⟨m, A, hm, hxA, hd⟩ := exists_perp_basis I.J I.J_det x hx0
  have hP := isPerp_perpSib I s x A hm hx hxA hd xf hxf
  have hPg := isPerp_perpSib I s x A hm hx hxA hd g hxg
  have hl := exists_sib I s x A hm hx hxA hd g hxg
    ((lamX I (1, g)).comap ((Matrix.toLin' A).restrictScalars (𝓞 I.E))) fun _ => Iff.rfl
  exact exists_of_split I s x (perpSib I s x A hm hx hxA hd xf hxf) A xf hP
    ((lamX I (1, g)).comap ((Matrix.toLin' A).restrictScalars (𝓞 I.E))) hl.2.1 hl.1 hl.2.2 g
    fun y hy => hPg.exists_split hy
end GlobalTheory.FinOrbit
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean
set_option maxHeartbeats 1000000
theorem solution : ∀ (I : AutInst) (s : Bool) (x : Fin I.n → I.E) (xf g : I.Gf), star x ⬝ᵥ (I.J *ᵥ x) = sgn I.E s → x ∈ lamX I (1, xf) → x ∈ lamX I (1, g) → ∃ h : I.Gf, (I.fmat h *ᵥ fun i => Formalism.UG.inclE (F := I.F) (Af I.F) (x i)) = (fun i => Formalism.UG.inclE (F := I.F) (Af I.F) (x i)) ∧ ∃ k ∈ I.Kset, g = h * xf * k := by
  first | exact @GlobalTheory.FinOrbit.exists_stab_mul_level | exact GlobalTheory.FinOrbit.exists_stab_mul_level | (intros; apply GlobalTheory.FinOrbit.exists_stab_mul_level <;> assumption)
