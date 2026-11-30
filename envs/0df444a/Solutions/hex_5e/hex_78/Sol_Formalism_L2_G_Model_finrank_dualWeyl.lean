-- Prove2me | solution 1 for Formalism.L2.G.Model.finrank_dualWeyl
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T06:57:40.207854+00:00
-- url     : https://prove2.me/submissions/bcc1ab2f-0775-43bd-b8b9-3bbdbcd36eaf

import Theorems.hex_02.hex_a7.Thm_Formalism_MainNotions_G_Joints_KP_dualWeyl_finrank
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_6a.hex_d8.Def_Formalism_PeriodIntegrals_AdmissibleModel_WeylDim
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_93.hex_5e.Def_Formalism_ThetaLogCoordinates_ResidueClassEstimates_FinalT
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Finset
open Formalism.L2.G.Model Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.InvariantFactorPaths.GelfandTsetlinBases

theorem aux_ext_sum {k : ℕ} (μ : Fin (k + 1) → ℤ) (hμ : 0 ≤ μ (Fin.last k)) (g : Formalism.L2.G.Model.UU k μ) (t : Fin (k + 1)) :
    ((∑ a, Formalism.L2.G.Model.ext μ g.1 a t : ℕ) : ℤ) = μ t := by
  rw [Fin.sum_univ_castSucc]
  induction t using Fin.lastCases with
  | last =>
    simp [Formalism.L2.G.Model.ext, hμ]
  | cast t' =>
    have hb := ((Formalism.L2.G.Model.mem_gtBox' μ _).mp g.2.2 t').2
    simp only [Formalism.L2.G.Model.ext, Fin.lastCases_castSucc, Fin.lastCases_last]
    have h0 : 0 ≤ μ t'.castSucc - ((∑ b, g.1 b t' : ℕ) : ℤ) := by
      have : ((∑ b, g.1 b t' : ℕ) : ℤ) ≤ μ t'.castSucc := hb
      omega
    rw [Nat.cast_add, Int.toNat_of_nonneg h0]
    ring

theorem aux_ext_cc {k : ℕ} (μ : Fin (k + 1) → ℤ) (g : Fin k → Fin k → ℕ) (a t : Fin k) :
    Formalism.L2.G.Model.ext μ g a.castSucc t.castSucc = g a t := by
  simp [Formalism.L2.G.Model.ext]

theorem aux_ext_cl {k : ℕ} (μ : Fin (k + 1) → ℤ) (g : Fin k → Fin k → ℕ) (a : Fin k) :
    Formalism.L2.G.Model.ext μ g a.castSucc (Fin.last k) = 0 := by
  simp [Formalism.L2.G.Model.ext]

theorem aux_ext_intl {k : ℕ} (μ : Fin (k + 1) → ℤ) (hμ : 0 ≤ μ (Fin.last k)) (g : Formalism.L2.G.Model.UU k μ) :
    Formalism.L2.G.Model.Intl (Formalism.L2.G.Model.ext μ g.1) := by
  intro l j hlj a
  have hl : l ≠ Fin.last k := by
    intro h
    have h1 := congrArg Fin.val h
    have := j.isLt
    simp only [Fin.val_last] at h1
    omega
  obtain ⟨l', rfl⟩ := Fin.exists_castSucc_eq.mpr hl
  induction a using Fin.lastCases with
  | cast a' =>
    rw [sum_le_castSucc, sum_lt_castSucc]
    induction j using Fin.lastCases with
    | last =>
      simp only [aux_ext_cl, Finset.sum_const_zero]
      exact Nat.zero_le _
    | cast j' =>
      simp only [aux_ext_cc]
      exact g.2.1 l' j' (by simpa using hlj) a'
  | last =>
    rw [sum_le_last, sum_lt_last]
    have hj := aux_ext_sum μ hμ g j
    have hbox := ((Formalism.L2.G.Model.mem_gtBox' μ _).mp g.2.2 l').1
    have e : l'.succ = j := by
      apply Fin.ext
      simp only [Fin.val_succ]
      simp only [Fin.val_castSucc] at hlj
      omega
    rw [e] at hbox
    simp only [aux_ext_cc]
    have : ((∑ a, Formalism.L2.G.Model.ext μ g.1 a j : ℕ) : ℤ) ≤ ((∑ b, g.1 b l' : ℕ) : ℤ) := by
      rw [hj]; exact hbox
    exact_mod_cast this

theorem aux_vanish {n : ℕ} (f : Fin n → Fin n → ℕ) (hf : Formalism.L2.G.Model.Intl f) :
    ∀ (t : ℕ) (ht : t < n) (a : Fin n), a.val < t → f a ⟨t, ht⟩ = 0 := by
  intro t
  induction t with
  | zero => intro _ a ha; omega
  | succ t ih =>
    intro ht a ha
    have h := hf ⟨t, by omega⟩ ⟨t+1, ht⟩ rfl a
    have h0 : ∑ b : Fin n with b < a, f b ⟨t, by omega⟩ = 0 := by
      refine Finset.sum_eq_zero (fun b hb => ?_)
      have : b < a := (Finset.mem_filter.mp hb).2
      have : b.val < a.val := this
      exact ih (by omega) b (by omega)
    rw [h0, Nat.le_zero, Finset.sum_eq_zero_iff] at h
    exact h a (by simp)

def aux_stepEquiv {k : ℕ} (μ : Fin (k + 1) → ℤ) (hμ : 0 ≤ μ (Fin.last k)) :
    Formalism.L2.G.Model.SSZ (k + 1) μ ≃ Formalism.L2.G.Model.UU k μ where
  toFun f := Formalism.L2.G.Model.rho μ f
  invFun g := ⟨Formalism.L2.G.Model.ext μ g.1, aux_ext_intl μ hμ g, aux_ext_sum μ hμ g⟩
  left_inv f := by
    apply Subtype.ext
    funext a t
    show Formalism.L2.G.Model.ext μ (Formalism.L2.G.Model.restr f.1) a t = f.1 a t
    have hz : ∀ a' : Fin k, f.1 a'.castSucc (Fin.last k) = 0 :=
      fun a' => aux_vanish f.1 f.2.1 k (by omega) a'.castSucc (by simp)
    induction a using Fin.lastCases with
    | cast a' =>
      induction t using Fin.lastCases with
      | last => rw [aux_ext_cl, hz]
      | cast t' => rw [aux_ext_cc]; rfl
    | last =>
      have hs := f.2.2 t
      rw [Fin.sum_univ_castSucc] at hs
      induction t using Fin.lastCases with
      | last =>
        rw [Finset.sum_eq_zero (fun a' _ => hz a'), zero_add] at hs
        simp only [Formalism.L2.G.Model.ext, Fin.lastCases_last]
        rw [← hs, Int.toNat_natCast]
      | cast t' =>
        simp only [Formalism.L2.G.Model.ext, Fin.lastCases_last, Fin.lastCases_castSucc, Formalism.L2.G.Model.restr]
        rw [← hs]
        push_cast
        omega
  right_inv g := by
    apply Subtype.ext
    funext a t
    show Formalism.L2.G.Model.ext μ g.1 a.castSucc t.castSucc = g.1 a t
    exact aux_ext_cc μ g.1 a t

theorem aux_finite (k : ℕ) (κ : Fin k → ℤ) : Finite (Formalism.L2.G.Model.SSZ k κ) := by
  have key : ∀ (f : Formalism.L2.G.Model.SSZ k κ) (a t : Fin k), f.1 a t < (∑ t, (κ t).toNat) + 1 := by
    intro f a t
    have h1 : f.1 a t ≤ ∑ a, f.1 a t := Finset.single_le_sum (f := fun a => f.1 a t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    have h2 : (∑ a, f.1 a t) = (κ t).toNat := by rw [← f.2.2 t, Int.toNat_natCast]
    have h3 : (κ t).toNat ≤ ∑ t, (κ t).toNat := Finset.single_le_sum (f := fun t => (κ t).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
    omega
  exact Finite.of_injective (fun f : Formalism.L2.G.Model.SSZ k κ => fun a t => (⟨f.1 a t, key f a t⟩ : Fin ((∑ t, (κ t).toNat) + 1)))
    (fun f g h => Subtype.ext (funext fun a => funext fun t => congrArg Fin.val (congrFun (congrFun h a) t)))

theorem aux_card : ∀ (k : ℕ) (κ : Fin k → ℤ), (∀ t, 0 ≤ κ t) → Nat.card (Formalism.L2.G.Model.SSZ k κ) = dGT k κ := by
  intro k
  induction k with
  | zero =>
    intro κ _
    have : Unique (Formalism.L2.G.Model.SSZ 0 κ) :=
      { default := ⟨fun a => a.elim0, fun l => l.elim0, fun t => t.elim0⟩
        uniq := fun f => Subtype.ext (funext fun a => a.elim0) }
    rw [Nat.card_unique]
    simp [dGT]
  | succ k ih =>
    intro κ hκ
    have hfin : ∀ ν : ↥(gtBox κ), Finite (Formalism.L2.G.Model.SSZ k ν.1) := fun ν => aux_finite k ν.1
    rw [Nat.card_congr ((aux_stepEquiv κ (hκ _)).trans (Formalism.L2.G.Model.fibEquiv κ)), Nat.card_sigma]
    show _ = dGT (k+1) κ
    rw [dGT, ← Finset.sum_coe_sort (gtBox κ)]
    refine Finset.sum_congr rfl (fun ν _ => ih ν.1 (fun t => ?_))
    exact (hκ t.succ).trans ((Formalism.L2.G.Model.mem_gtBox' κ ν.1).mp ν.2 t).1
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.InvariantFactorPaths.GelfandTsetlinBases
theorem _root_.solution (K : Type) [Field K] (k : ℕ) (ν : Fin k → ℕ) :
    Module.finrank K (dualWeyl K k k ν) = dGT k (fun t => (ν t : ℤ))  := by
  have h := (Formalism.MainNotions.G.Joints.KP.dualWeyl_finrank (K := K) k ν).2
  rw [h]
  show Nat.card ↥(ssIdx k k ν) = _
  rw [Nat.card_congr (Formalism.L2.G.Model.ssEquiv k ν)]
  exact aux_card k _ (fun t => Int.natCast_nonneg _)

