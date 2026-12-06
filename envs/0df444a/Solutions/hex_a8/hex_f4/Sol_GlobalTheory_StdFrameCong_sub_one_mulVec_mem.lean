-- Prove2me | solution 1 for GlobalTheory.StdFrameCong.sub_one_mulVec_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:23:00.553269+00:00
-- url     : https://prove2.me/submissions/8d18fc5b-a19b-464f-9bee-136ee014e988

import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_46.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongruenceLevelMapsIntoLatticeCongruence
import Theorems.hex_e4.hex_23.Thm_GlobalTheory_StdFrameCong_one_sub_signAt
import Theorems.hex_b4.hex_78.Thm_GlobalTheory_StdFrameCong_swap_mul_single
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.StdFrameCong
variable {A R : Type} [CommRing A] [CommRing R] (e : A →+* R) {n r : ℕ}
  (β : Matrix (Fin r) (Fin n) R) (β' : Matrix (Fin n) (Fin r) R)
variable {e β β'}
theorem solution (hββ' : β * β' = 1) (hβ'β : β' * β = 1) (K : AddSubgroup (Fin r → R)) (T : Subring A)
    (hT : ∀ c ∈ T, ∀ w ∈ K, e c • w ∈ K) (hsign : ∀ j : Fin n, Keeps e β β' K (signAt j))
    (hperm : ∀ i j : Fin n, ∀ X, Keeps e β β' K X → Keeps e β β' K ((Equiv.swap i j).permMatrix A * X))
    (N : ℕ) (X : Matrix (Fin n) (Fin n) A)
    (hX : ∀ i j, ∃ y ∈ T, X i j - (1 : Matrix (Fin n) (Fin n) A) i j = ((2 * N : ℕ) : A) * y) :
    ∀ z ∈ K, ∃ w ∈ K, (β * X.map e * β') *ᵥ z - z = N • w := by
  have hf1 : β * (1 : Matrix (Fin n) (Fin n) A).map e * β' = 1 := by
    rw [Matrix.map_one _ (map_zero e) (map_one e), Matrix.mul_one, hββ']
  have hfsub : ∀ X Y : Matrix (Fin n) (Fin n) A, β * (X - Y).map e * β' = β * X.map e * β' - β * Y.map e * β' :=
    fun X Y => by rw [Matrix.map_sub _ (map_sub e), Matrix.mul_sub, Matrix.sub_mul]
  have hfadd : ∀ X Y : Matrix (Fin n) (Fin n) A, β * (X + Y).map e * β' = β * X.map e * β' + β * Y.map e * β' :=
    fun X Y => by rw [Matrix.map_add _ (map_add e), Matrix.mul_add, Matrix.add_mul]
  have hfsmul : ∀ (c : A) (X : Matrix (Fin n) (Fin n) A), β * (c • X).map e * β' = e c • (β * X.map e * β') :=
    fun c X => by
      have : (c • X).map e = e c • X.map e := by
        ext i j; simp
      rw [this, Matrix.mul_smul, Matrix.smul_mul]
  have g1 : Keeps e β β' K 1 := fun y hy => by rw [hf1, Matrix.one_mulVec]; exact hy
  have gsub : ∀ X Y, Keeps e β β' K X → Keeps e β β' K Y → Keeps e β β' K (X - Y) := fun X Y hX hY y hy => by
    unfold Keeps at *; rw [hfsub, Matrix.sub_mulVec]; exact sub_mem (hX y hy) (hY y hy)
  have gadd : ∀ X Y, Keeps e β β' K X → Keeps e β β' K Y → Keeps e β β' K (X + Y) := fun X Y hX hY y hy => by
    unfold Keeps at *; rw [hfadd, Matrix.add_mulVec]; exact add_mem (hX y hy) (hY y hy)
  have g0 : Keeps e β β' K 0 := by
    have h := gsub 1 1 g1 g1
    rwa [sub_self] at h
  have gsmul : ∀ c ∈ T, ∀ X, Keeps e β β' K X → Keeps e β β' K (c • X) := fun c hc X hX y hy => by
    unfold Keeps at *; rw [hfsmul, Matrix.smul_mulVec]; exact hT c hc _ (hX y hy)
  have gsingle : ∀ i j : Fin n, Keeps e β β' K (single i j 2) := fun i j => by
    rw [← swap_mul_single, ← one_sub_signAt]
    exact hperm i j _ (gsub _ _ g1 (hsign j))
  choose y hyI hyE using hX
  let Z : Matrix (Fin n) (Fin n) A := Matrix.of fun i j => 2 * y i j
  have gZ : Keeps e β β' K Z := by
    rw [Matrix.matrix_eq_sum_single Z]
    refine Finset.sum_induction _ (Keeps e β β' K) gadd g0 fun i _ => ?_
    refine Finset.sum_induction _ (Keeps e β β' K) gadd g0 fun j _ => ?_
    have e1 : single i j (Z i j) = y i j • single i j (2 : A) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_comm]
      rfl
    rw [e1]
    exact gsmul _ (hyI i j) _ (gsingle i j)
  have hZ : X - 1 = (N : A) • Z := by
    ext i j
    rw [Matrix.sub_apply, hyE i j]
    simp only [Matrix.smul_apply, smul_eq_mul, Z, Matrix.of_apply]
    push_cast
    ring
  intro z hz
  refine ⟨(β * Z.map e * β') *ᵥ z, gZ z hz, ?_⟩
  have h1 : (β * X.map e * β') *ᵥ z - z = (β * (X - 1).map e * β') *ᵥ z := by
    rw [hfsub, hf1, Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [h1, hZ, hfsmul, Matrix.smul_mulVec, map_natCast, Nat.cast_smul_eq_nsmul]
