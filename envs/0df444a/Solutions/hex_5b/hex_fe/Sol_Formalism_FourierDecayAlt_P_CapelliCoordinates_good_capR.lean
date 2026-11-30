-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CapelliCoordinates.good_capR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T06:29:47.587456+00:00
-- url     : https://prove2.me/submissions/cadbdee3-f93a-4146-af00-49f8842d0795

import Definitions.hex_41.hex_47.Def_Formalism_HermitianCurvature_FrameMinor
import Definitions.hex_ba.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorRepresentations
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_fa.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliCoordinates
import Theorems.hex_3c.hex_c9.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_add
import Theorems.hex_67.hex_e8.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_smul
import Theorems.hex_c5.hex_7a.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_sup_sum
import Theorems.hex_5c.hex_2f.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_lie
import Theorems.hex_7b.hex_e7.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_good_rz
import Theorems.hex_e9.hex_cd.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_good_factor
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_e0.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_add
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_e2.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_smul
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_c4.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx2_good_id
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Matrix Finset
open scoped ContDiff
noncomputable section
namespace Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace CapelliCoordinates
section Parts
variable {n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
end Parts
section Sup
variable {k r : ℕ} {i : Fin (r + 1)}
private theorem sup_single_of_inV (p q : Fin (2 * r + k + 1)) (hp : Qx2.inV k r i p) (hq : Qx2.inV k r i q) :
    Sup k r i (Matrix.single p q (1 : ℂ)) := by
  have hi := i.isLt
  have hcol : ∀ (M : Mx k r) (x y : Fin (2 * r + k + 1)), (M *ᵥ bvec x) y = M y x := by
    intro M x y
    simp [bvec, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hz : ∀ x y : Fin (2 * r + k + 1), Qx2.inV k r i x → ¬ Qx2.inV k r i y → Hpk k r x y = 0 := by
    intro x y hx hy
    have hne : x ≠ y := by rintro rfl; exact hy hx
    simp only [Qx2.inV] at hx hy
    simp only [Hpk, hne, and_false, ↓reduceIte]
    rw [if_neg (by omega), if_neg (by omega)]
  intro x hx
  have hne : q ≠ x := by rintro rfl; exact hx hq
  refine ⟨?_, ?_⟩
  · ext y
    rw [hcol]
    simp [Matrix.single_apply, hne]
  · ext y
    rw [hcol, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hz' : z = p
    · subst hz'
      rw [hz _ _ hp hx, mul_zero]
    · rw [Matrix.mul_apply, Finset.sum_eq_zero, zero_mul]
      intro w _
      simp [Matrix.conjTranspose_apply, Matrix.single_apply, Ne.symm hz']
end Sup
section Lin
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
end Lin
end CapelliCoordinates
namespace CapelliCoordinates
section Cap
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
private theorem apply_eq_zero_of_inWb_not_inV {v : Fin (2 * r + k + 1) → ℂ} (hv : inWb k r v) {p : Fin (2 * r + k + 1)}
    (hp : ¬ Qx2.inV k r (Fin.last r) p) : v p = 0 := by
  apply hv
  unfold Qx2.inV at hp
  simp only [Fin.val_last] at hp
  omega
private theorem herm_bvec_eq_zero_of_not_inV {v : Fin (2 * r + k + 1) → ℂ} (hv : inWb k r v) {p : Fin (2 * r + k + 1)}
    (hp : ¬ Qx2.inV k r (Fin.last r) p) : herm (Hpk k r) (bvec p) v = 0 := by
  have hcol : ∀ q, (Hpk k r *ᵥ bvec p) q = Hpk k r q p := by
    intro q
    simp [bvec, Matrix.mulVec, dotProduct, Pi.single_apply]
  unfold Qx2.inV at hp
  simp only [Fin.val_last] at hp
  unfold herm
  simp only [dotProduct, hcol]
  apply Finset.sum_eq_zero
  intro q _
  by_cases hq : q.val < r ∨ r + k < q.val
  · simp [hv q hq]
  · have hp' : p.val < r ∨ r + k < p.val := by omega
    have hne : q ≠ p := fun h => by subst h; omega
    have h0 : Hpk k r q p = 0 := by
      simp only [Hpk, hne, and_false, ↓reduceIte]
      rw [if_neg (by omega), if_neg (by omega)]
    rw [h0, mul_zero]
private theorem unitB_eq_sum_single_of_inWb {m : ℕ} (Bs : Fin m → Fin (2 * r + k + 1) → ℂ) (hB : ∀ a, inWb k r (Bs a)) (a b : Fin m) :
    unitB (Hpk k r) Bs a b = ∑ c, ∑ d, (Bs a (posL k r (Fin.last r) c) *
      herm (Hpk k r) (bvec (posL k r (Fin.last r) d)) (Bs b)) •
        Matrix.single (posL k r (Fin.last r) c) (posL k r (Fin.last r) d) (1 : ℂ) := by
  have hinj : ∀ c c' : Fin (mdim k r (Fin.last r)), posL k r (Fin.last r) c = posL k r (Fin.last r) c' → c = c' := by
    intro c c' h
    ext
    simp only [posL, Fin.ext_iff] at h
    omega
  have hlast' : ∀ c : Fin (mdim k r (Fin.last r)), Qx2.inV k r (Fin.last r) (posL k r (Fin.last r) c) := by
    intro c
    have hc := c.isLt
    simp only [Qx2.inV, posL, mdim, Fin.val_last] at hc ⊢
    omega
  have hsurj : ∀ p, Qx2.inV k r (Fin.last r) p → ∃ c, posL k r (Fin.last r) c = p := by
    intro p hp
    simp only [Qx2.inV, Fin.val_last] at hp
    refine ⟨⟨p.val - r, ?_⟩, ?_⟩
    · simp only [mdim, Fin.val_last]
      omega
    · ext
      simp only [posL, Fin.val_last]
      omega
  ext p q
  simp only [unitB, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  by_cases hp : Qx2.inV k r (Fin.last r) p
  · by_cases hq : Qx2.inV k r (Fin.last r) q
    · obtain ⟨c0, rfl⟩ := hsurj p hp
      obtain ⟨d0, rfl⟩ := hsurj q hq
      rw [Fintype.sum_eq_single c0, Fintype.sum_eq_single d0]
      · simp
      · intro d hd
        have hne : posL k r (Fin.last r) d ≠ posL k r (Fin.last r) d0 := fun h => hd (hinj _ _ h)
        simp [hne]
      · intro c hc
        have hne : posL k r (Fin.last r) c ≠ posL k r (Fin.last r) c0 := fun h => hc (hinj _ _ h)
        apply Finset.sum_eq_zero
        intro d _
        simp [hne]
    · rw [herm_bvec_eq_zero_of_not_inV (hB b) hq, mul_zero]
      symm
      apply Finset.sum_eq_zero
      intro c _
      apply Finset.sum_eq_zero
      intro d _
      have hne : posL k r (Fin.last r) d ≠ q := fun h => hq (h ▸ hlast' d)
      simp [hne]
  · rw [apply_eq_zero_of_inWb_not_inV (hB a) hp, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro c _
    apply Finset.sum_eq_zero
    intro d _
    have hne : posL k r (Fin.last r) c ≠ p := fun h => hp (h ▸ hlast' c)
    simp [hne]
end Cap
end CapelliCoordinates
namespace CapelliCoordinates
section Frame
variable {k r : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Set (Mx k r)}
end Frame
end CapelliCoordinates
end Formalism.FourierDecayAlt.P
end
end

set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CapelliCoordinates
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
namespace Formalism.FourierDecayAlt.P.CapelliCoordinates
theorem _root_.solution (hD : IsOpen D) {m : ℕ} (Bs : Fin m → Fin (2 * r + k + 1) → ℂ) (hB : ∀ a, inWb k r (Bs a)) (w : ℂ) :
    Qx2.Good k r i D (capR (E := E) k r Bs w) := by
  have hcong : ∀ {T S : (Mx k r → E) → Mx k r → E}, Qx2.Good k r i D T → (∀ f x, T f x = S f x) →
      Qx2.Good k r i D S := by
    intro T S hT e
    have : S = T := funext fun f => funext fun x => (e f x).symm
    subst this
    exact hT
  have hZ : ∀ a b, Qx2.Good k r i D (RZ (E := E) (Hpk k r) (unitB (Hpk k r) Bs a b)) := by
    intro a b
    have hs : Sup k r i (unitB (Hpk k r) Bs a b) := by
      rw [unitB_eq_sum_single_of_inWb Bs hB a b]
      refine sup_sum _ _ fun c _ => sup_sum _ _ fun d _ => (sup_single_of_inV _ _ ?_ ?_).smul _ <;>
      · have hc := c.isLt
        have hd := d.isLt
        have hi := i.isLt
        simp only [Qx2.inV, posL, mdim, Fin.val_last] at hc hd ⊢
        omega
    obtain ⟨h1, h2⟩ := hs.lie
    exact good_rz hD h1 h2
  have hfold : ∀ (L : List ((Mx k r → E) → Mx k r → E)), (∀ T ∈ L, Qx2.Good k r i D T) →
      Qx2.Good k r i D (fun f => L.foldr (fun T h => T h) f) := by
    intro L hL
    induction L with
    | nil => exact Qx2.good_id
    | cons T L ih =>
      exact (hL T List.mem_cons_self).comp (ih fun S hS => hL S (List.mem_cons_of_mem _ hS))
  have hsum : ∀ (s : Finset (Equiv.Perm (Fin m))) (c : Equiv.Perm (Fin m) → ℂ)
      (T : Equiv.Perm (Fin m) → (Mx k r → E) → Mx k r → E),
      (∀ σ, Qx2.Good k r i D (T σ)) → Qx2.Good k r i D (fun f => ∑ σ ∈ s, c σ • T σ f) := by
    intro s c T hT
    induction s using Finset.cons_induction with
    | empty => exact hcong (Qx2.good_id.smul 0) (fun f x => by simp)
    | cons σ s hσ ih => exact hcong (((hT σ).smul (c σ)).add ih) (fun f x => by simp [Finset.sum_insert hσ])
  unfold capR qmF
  refine hsum _ _ _ fun σ => hfold _ fun T hT => ?_
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hT
  exact good_factor (hZ _ _) _ _
end Formalism.FourierDecayAlt.P.CapelliCoordinates
