-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_unipotent_pluckerCoord_eq_5a5368258170
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:07:02.032875+00:00
-- url     : https://prove2.me/submissions/2a310906-2d34-4b73-9278-30259131ab5c

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_36.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PUnipotentCoordinates
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero


section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial Finset
noncomputable section
private lemma leadCols_strictMono {N : ℕ} (m l : Fin N) (h : l < m) :
    StrictMono (leadCols m l) := by
  intro i j hij
  have hij' : i.val < j.val := hij
  have hlm : l.val < m.val := h
  unfold leadCols
  by_cases hi : i.val < l.val <;> by_cases hj : j.val < l.val <;>
    simp only [hi, hj, dite_true, dite_false, Fin.lt_def] <;> omega
private lemma leadCols_mem {N : ℕ} (m l : Fin N) (j : Fin (l.val + 1)) :
    leadCols m l j ∈ insert m (Finset.Iio l) := by
  unfold leadCols
  split_ifs with hj
  · exact Finset.mem_insert_of_mem (Finset.mem_Iio.2 (Fin.lt_def.2 hj))
  · exact Finset.mem_insert_self _ _
private lemma card_leadCols {N : ℕ} (m l : Fin N) (h : l < m) :
    (insert m (Finset.Iio l)).card = l.val + 1 := by
  rw [Finset.card_insert_of_notMem (by simp [not_lt.2 h.le]), Fin.card_Iio]
end
end GroundTheory.Heights₂.Heights.FlagBundles
end

set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial Finset
noncomputable section
namespace GroundTheory.Heights₂.Heights.FlagBundles
theorem _root_.solution {R : Type} [CommRing R] {N : ℕ} (a : LowerPairs N → R)
    (m l : Fin N) (h : l < m) :
    pluckerCoord (firstRows (unipotentMatrix a) (l.val + 1) l.isLt) (insert m (Finset.Iio l)) =
      a ⟨(m, l), h⟩ := by
  have hc := card_leadCols m l h
  have hemb : ((insert m (Finset.Iio l)).orderEmbOfFin hc : Fin (l.val + 1) → Fin N) =
      leadCols m l :=
    (Finset.orderEmbOfFin_unique hc (leadCols_mem m l) (leadCols_strictMono m l h)).symm
  have hlm : l.val < m.val := h
  unfold pluckerCoord
  rw [dif_pos hc]
  set M := (firstRows (unipotentMatrix a) (l.val + 1) l.isLt).submatrix id
    ((insert m (Finset.Iio l)).orderEmbOfFin hc) with hM
  have hentry : ∀ i j : Fin (l.val + 1),
      M i j = unipotentMatrix a (Fin.castLE l.isLt i) (leadCols m l j) := by
    intro i j
    simp only [hM, Matrix.submatrix_apply, id, firstRows, hemb]
  have htri : M.IsUpperTriangular := by
    intro i j hji
    have hji' : j.val < i.val := hji
    rw [hentry]
    have hj : j.val < l.val := by have := i.isLt; omega
    simp only [unipotentMatrix, leadCols, hj, dite_true, Matrix.of_apply]
    rw [dif_neg, if_neg]
    · intro he; have := congrArg Fin.val he; simp at this; omega
    · intro hlt; have := Fin.lt_def.1 hlt; simp at this; omega
  rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_castSucc]
  have hone : ∀ i : Fin l.val, M i.castSucc i.castSucc = 1 := by
    intro i
    rw [hentry]
    have hi : (i.castSucc : Fin (l.val + 1)).val < l.val := by simp
    simp only [unipotentMatrix, leadCols, hi, dite_true, Matrix.of_apply]
    rw [dif_neg, if_pos]
    · ext; simp
    · intro hlt; have := Fin.lt_def.1 hlt; simp at this
  have hlast : M (Fin.last l.val) (Fin.last l.val) = a ⟨(m, l), h⟩ := by
    rw [hentry]
    have hl : ¬ (Fin.last l.val).val < l.val := by simp
    have hcast : (Fin.castLE l.isLt (Fin.last l.val) : Fin N) = l := by ext; simp
    simp only [unipotentMatrix, leadCols, hl, dite_false, Matrix.of_apply, hcast]
    rw [dif_pos h]
  rw [Finset.prod_eq_one (fun i _ => hone i), hlast, one_mul]
end GroundTheory.Heights₂.Heights.FlagBundles
