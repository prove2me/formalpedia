-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.f6
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T05:38:05.531228+00:00
-- url     : https://prove2.me/submissions/82343cfa-28f0-4578-85c2-33e407a13042

import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Mathlib.Tactic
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
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {r : ℕ}
omit [StarRing A]
variable (L : LevelData A r)
theorem _root_.solution : L.ζi * L.GG * (L.GGi * (L.ζbi * L.ζ)) = L.ζbi  := by
  let S := Subring.closure L.fns
  letI : CommRing S := Subring.closureCommRingOfComm (fun a ha b hb => L.fns_comm a ha b hb)
  have mk : ∀ x, x ∈ L.fns → x ∈ S := fun x hx => Subring.subset_closure hx
  let z : S := ⟨L.ζ, mk _ (Aux.mz L)⟩
  let zi : S := ⟨L.ζi, mk _ (Aux.mzi L)⟩
  let zbi : S := ⟨L.ζbi, mk _ (Aux.mzbi L)⟩
  let g : S := ⟨L.GG, mk _ (Aux.mG L)⟩
  let gi : S := ⟨L.GGi, mk _ (Aux.mGi L)⟩
  have e : zi * g * (gi * (zbi * z)) = (g * gi) * (zi * z) * zbi := by ring
  have e' := congrArg Subtype.val e
  change L.ζi * L.GG * (L.GGi * (L.ζbi * L.ζ)) = (L.GG * L.GGi) * (L.ζi * L.ζ) * L.ζbi at e'
  rw [e', L.GG_GGi, L.ζi_ζ, one_mul, one_mul]

