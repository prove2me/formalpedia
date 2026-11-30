-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.MulBy.pow
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T05:38:10.46442+00:00
-- url     : https://prove2.me/submissions/1ea2cc89-2a1f-4d56-864a-f4e4df293462

import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Definitions.hex_c0.hex_17.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieRad
import Mathlib.Tactic
import Theorems.hex_49.hex_c9.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_SRel_pow
set_option maxHeartbeats 1000000

section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD

namespace Aux
section
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)

theorem com {x y : A} (hx : x ∈ L.fns) (hy : y ∈ L.fns) : x * y = y * x := L.fns_comm x hx y hy

theorem mz : L.ζ ∈ L.fns := by unfold LevelData.fns; simp
theorem mzi : L.ζi ∈ L.fns := by unfold LevelData.fns; simp
theorem mzb : L.ζb ∈ L.fns := by unfold LevelData.fns; simp
theorem mzbi : L.ζbi ∈ L.fns := by unfold LevelData.fns; simp
theorem mG : L.GG ∈ L.fns := by unfold LevelData.fns; simp
theorem mGi : L.GGi ∈ L.fns := by unfold LevelData.fns; simp
theorem mcb (l : Fin r) : L.cb l ∈ L.fns := by
  unfold LevelData.fns
  exact Or.inl (Or.inl (Or.inr ⟨l, rfl⟩))

theorem Drb_com {y : A} (hy : y ∈ L.fns) : Commute L.Drb y := by
  unfold LevelData.Drb
  refine Commute.list_prod_left _ _ (fun x hx => ?_)
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  exact com L (mcb L i) hy

/-- W = ζ ζb GGi -/
theorem nabs_W : L.nabs * (L.ζ * L.ζb * L.GGi) =
    (L.ζ * L.ζb * L.GGi) * (L.nabs + L.TT • (L.ζbi * L.GGi)) := by
  have h1 : L.nabs * (L.ζ * L.ζb * L.GGi)
      = L.ζ * L.ζb * L.GGi * L.nabs - L.ζ * L.GGi + L.ζ * L.ζb * (L.ζ * L.GGi * L.GGi) := by
    have e : L.nabs * (L.ζ * L.ζb * L.GGi) = L.nabs * L.ζ * L.ζb * L.GGi := by simp only [mul_assoc]
    rw [e, L.nabs_ζ, mul_assoc L.ζ L.nabs, L.nabs_ζb]
    have e2 : L.ζ * (L.ζb * L.nabs - 1) * L.GGi = L.ζ * L.ζb * (L.nabs * L.GGi) - L.ζ * L.GGi := by
      rw [mul_sub, mul_one, sub_mul]; simp only [mul_assoc]
    rw [e2, L.nabs_GGi, mul_add]
    simp only [mul_assoc]
    abel
  have h2 : L.ζ * L.GGi = L.ζ * L.GGi * (L.GG) * L.GGi := by
    rw [mul_assoc (L.ζ * L.GGi), L.GG_GGi, mul_one]
  have key : L.ζ * L.ζb * (L.ζ * L.GGi * L.GGi) - L.ζ * L.GGi
      = (L.ζ * L.ζb * L.GGi) * (L.TT • (L.ζbi * L.GGi)) := by
    have l1 : L.ζ * L.ζb * (L.ζ * L.GGi * L.GGi) = (L.ζ * L.GGi) * ((L.ζ * L.ζb) * L.GGi) := by
      have c1 : Commute L.GGi (L.ζ * L.ζb) :=
        (show Commute L.GGi L.ζ from com L (mGi L) (mz L)).mul_right (com L (mGi L) (mzb L))
      have c2 : Commute (L.ζ * L.ζb) L.ζ :=
        (Commute.refl L.ζ).mul_left (com L (mzb L) (mz L))
      calc L.ζ * L.ζb * (L.ζ * L.GGi * L.GGi) = (L.ζ * L.ζb * L.ζ) * L.GGi * L.GGi := by simp only [mul_assoc]
        _ = L.ζ * ((L.ζ * L.ζb) * L.GGi) * L.GGi := by rw [c2.eq]; simp only [mul_assoc]
        _ = L.ζ * (L.GGi * (L.ζ * L.ζb)) * L.GGi := by rw [c1.eq]
        _ = (L.ζ * L.GGi) * ((L.ζ * L.ζb) * L.GGi) := by simp only [mul_assoc]
    have l2 : L.ζ * L.ζb = L.GG + algebraMap ℂ A L.TT := by rw [L.GG_def]; abel
    have l3 : (L.ζ * L.ζb) * L.GGi = 1 + L.TT • L.GGi := by
      rw [l2, add_mul, L.GG_GGi, Algebra.smul_def]
    have l4 : (L.ζ * L.ζb * L.GGi) * (L.ζbi * L.GGi) = L.ζ * L.GGi * L.GGi := by
      have c3 : L.GGi * L.ζbi = L.ζbi * L.GGi := com L (mGi L) (mzbi L)
      calc (L.ζ * L.ζb * L.GGi) * (L.ζbi * L.GGi) = L.ζ * L.ζb * (L.GGi * L.ζbi) * L.GGi := by simp only [mul_assoc]
        _ = L.ζ * (L.ζb * L.ζbi) * L.GGi * L.GGi := by rw [c3]; simp only [mul_assoc]
        _ = _ := by rw [L.ζb_ζbi, mul_one]
    rw [mul_smul_comm, l4, l1, l3, mul_add, mul_one, add_sub_cancel_left, mul_smul_comm]
  rw [h1, mul_add, ← key]
  abel

theorem W_comm_u : Commute (L.ζ * L.ζb * L.GGi) (L.ζ * L.GGi) ∧ Commute (L.ζ * L.ζb * L.GGi) (L.ζbi * L.GGi) := by
  have h : ∀ y ∈ L.fns, Commute (L.ζ * L.ζb * L.GGi) y := fun y hy =>
    ((show Commute L.ζ y from com L (mz L) hy).mul_left (com L (mzb L) hy)).mul_left (com L (mGi L) hy)
  exact ⟨(h _ (mz L)).mul_right (h _ (mGi L)), (h _ (mzbi L)).mul_right (h _ (mGi L))⟩

theorem m0_W (Y c : ℂ) : (L.m0 Y - c • (L.ζbi * L.GGi)) * (L.ζ * L.ζb * L.GGi) =
    (L.ζ * L.ζb * L.GGi) * (L.m0 Y - (c + L.TT) • (L.ζbi * L.GGi)) := by
  obtain ⟨cu, cv⟩ := W_comm_u L
  unfold LevelData.m0
  rw [← Algebra.smul_def]
  rw [sub_mul, sub_mul, neg_mul, nabs_W, mul_sub, mul_sub, mul_neg, smul_mul_assoc, smul_mul_assoc,
    ← cu.eq, ← cv.eq, mul_smul_comm, mul_smul_comm, mul_add, mul_smul_comm, add_smul]
  abel

theorem m0_Wpow (Y : ℂ) (n : ℕ) : L.m0 Y * (L.ζ * L.ζb * L.GGi) ^ n =
    (L.ζ * L.ζb * L.GGi) ^ n * (L.m0 Y - ((n : ℂ) * L.TT) • (L.ζbi * L.GGi)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, m0_W, ← mul_assoc]
    congr 2
    push_cast
    ring_nf
end
end Aux

namespace Aux
theorem act_mul {P : M.Par} (a b : MA.A P (MA.DQ P)) (f : M.Ty P → MA.SmQ P.r P.TT) :
    MA.actA P (a * b) f = MA.actA P a (MA.actA P b f) := by
  funext π
  have key : ∀ (s : Finset (M.Ty P)) (g : M.Ty P → (MA.DQ P).Pr) (v : MA.SmQ P.r P.TT),
      (∑ j ∈ s, g j).1 v = ∑ j ∈ s, (g j).1 v := by
    intro s g v
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, ← ih]; rfl
  have h1 : ∀ x, ((a * b) π x).1 (f x) = ∑ j, (a π j).1 ((b j x).1 (f x)) :=
    fun x => key Finset.univ (fun j => a π j * b j x) (f x)
  have h2 : ∀ j, (a π j).1 (∑ x, (b j x).1 (f x)) = ∑ x, (a π j).1 ((b j x).1 (f x)) :=
    fun j => map_sum _ _ _
  refine Eq.trans (show MA.actA P (a * b) f π = ∑ x, ∑ j, (a π j).1 ((b j x).1 (f x)) from
    Finset.sum_congr rfl (fun x _ => h1 x)) ?_
  refine Eq.trans Finset.sum_comm ?_
  exact Finset.sum_congr rfl (fun j _ => (h2 j).symm)
theorem act_one {P : M.Par} (f : M.Ty P → MA.SmQ P.r P.TT) : MA.actA P (1 : MA.A P (MA.DQ P)) f = f := by
  funext π
  have hd : (1 : MA.A P (MA.DQ P)) π π = 1 := Matrix.one_apply_eq π
  have ho : ∀ x, x ≠ π → (1 : MA.A P (MA.DQ P)) π x = 0 := fun x hx => Matrix.one_apply_ne (Ne.symm hx)
  unfold MA.actA
  refine (Finset.sum_eq_single π (fun x _ hx => ?_) (fun h => absurd (Finset.mem_univ _) h)).trans ?_
  · exact (congrArg (fun z => z.1 (f x)) (ho x hx)).trans rfl
  · exact (congrArg (fun z => z.1 (f π)) hd).trans rfl
end Aux
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {P : M.Par} {L : LevelData (MA.A P (MA.DQ P)) P.r}
theorem _root_.solution {a : MA.A P (MA.DQ P)} {φ} (ha : MulBy a φ) (n : ℕ) : MulBy (a ^ n) fun q => φ q ^ n  := by
  induction n with
  | zero =>
    intro f ρ q
    rw [pow_zero, Aux.act_one]
    simp only [pow_zero, one_mul]
  | succ n ih =>
    intro f ρ q
    rw [pow_succ, Aux.act_mul, ih, ha]
    simp only [pow_succ]
    ring

