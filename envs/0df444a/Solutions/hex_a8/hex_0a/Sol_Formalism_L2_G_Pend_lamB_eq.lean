-- Prove2me | solution 1 for Formalism.L2.G.Pend.lamB_eq
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T01:47:33.205043+00:00
-- url     : https://prove2.me/submissions/d4b66de0-c661-49df-a7d9-ce992d5db07a

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Mathlib.Tactic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
set_option maxHeartbeats 1000000

section
open Formalism.L2.G.Pend Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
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
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
  (j : ℕ) (B : ∀ v : X.Pl, GL (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v))
theorem _root_.solution : MvPolynomial.aeval (linT fun x y => algebraMap Kc (XspC (X.Pj (j + 1)) Kc) (LkB X Kc j B x y)) = lamB X Kc j B  := by
  classical
  refine MvPolynomial.algHom_ext (fun y => ?_)
  rw [MvPolynomial.aeval_X]
  unfold Formalism.L2.G.Pend.lamB
  rw [MvPolynomial.aeval_X]
  unfold Formalism.L2.G.Pend.linT Formalism.L2.G.Pend.lamF
  obtain ⟨v, s, a0, b⟩ := y
  have e : ∀ x : X.ZA j, (MvPolynomial.C (algebraMap Kc (XspC (X.Pj (j + 1)) Kc) (Formalism.L2.G.Pend.LkB X Kc j B x ⟨v, (s, a0, b)⟩)) : Formalism.L2.G.Pend.DA X Kc j) * MvPolynomial.X x
      = ∑ a, if x = (⟨v, (s, a, b)⟩ : X.ZA j) then MvPolynomial.C (algebraMap Kc (XspC (X.Pj (j + 1)) Kc) (Formalism.L2.G.Pend.cf X Kc j B v s a a0)) * MvPolynomial.X (⟨v, (s, a, b)⟩ : X.ZA j) else 0 := by
    intro x
    obtain ⟨v', s', a', b'⟩ := x
    by_cases h : ∃ a, (⟨v', (s', a', b')⟩ : X.ZA j) = ⟨v, (s, a, b)⟩
    · obtain ⟨a, ha⟩ := h
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 ha
      have h3 := eq_of_heq h2
      obtain ⟨rfl, h4⟩ := Prod.mk.inj h3
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
      rw [Finset.sum_eq_single a']
      · rw [if_pos rfl]
        have : Formalism.L2.G.Pend.LkB X Kc j B ⟨v', (s', a', b')⟩ ⟨v', (s', a0, b')⟩ = Formalism.L2.G.Pend.cf X Kc j B v' s' a' a0 := by
          unfold Formalism.L2.G.Pend.LkB
          rw [Finset.sum_eq_single a0]
          · rw [if_pos rfl]
          · intro c _ hc
            rw [if_neg]
            intro h
            have h' := eq_of_heq (Sigma.mk.inj_iff.1 h).2
            exact hc (congrArg (fun t => t.2.1) h').symm
          · simp
        rw [this]
      · intro c _ hc
        rw [if_neg]
        intro h
        have h' := eq_of_heq (Sigma.mk.inj_iff.1 h).2
        exact hc (congrArg (fun t => t.2.1) h').symm
      · simp
    · have z : Formalism.L2.G.Pend.LkB X Kc j B ⟨v', (s', a', b')⟩ ⟨v, (s, a0, b)⟩ = 0 := by
        unfold Formalism.L2.G.Pend.LkB
        refine Finset.sum_eq_zero (fun c _ => if_neg (fun hh => ?_))
        obtain ⟨hv, h2⟩ := Sigma.mk.inj_iff.1 hh
        subst hv
        have h3 := eq_of_heq h2
        obtain ⟨hs, h4⟩ := Prod.mk.inj h3
        obtain ⟨_, hb⟩ := Prod.mk.inj h4
        subst hs
        subst hb
        exact h ⟨a', rfl⟩
      rw [z, map_zero, MvPolynomial.C_0, zero_mul]
      symm
      exact Finset.sum_eq_zero (fun a _ => if_neg (fun hh => h ⟨a, hh⟩))
  rw [Finset.sum_congr rfl (fun x _ => e x), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]

