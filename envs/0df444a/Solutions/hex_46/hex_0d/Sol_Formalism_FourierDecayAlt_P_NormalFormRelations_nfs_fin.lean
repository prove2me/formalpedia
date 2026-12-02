-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.nfs_fin
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:52:43.187689+00:00
-- url     : https://prove2.me/submissions/87ce6f79-bac3-43ee-8f0f-45517b164f78

import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Definitions.hex_c0.hex_17.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieRad
import Mathlib.Tactic
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
set_option maxHeartbeats 1000000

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
theorem _root_.solution {Q x : MA.A P (MA.DQ P)} {n : ℕ} (hx : x ∈ NFs L (BB P L) Q n) :
    ∃ (m : ℕ) (b : Fin m → MA.A P (MA.DQ P)) (u : Fin m → List (MA.A P (MA.DQ P))),
      (∀ j, b j ∈ Submonoid.closure (MA.bddSet P L)) ∧ (∀ j, (u j).length = n ∧ ∀ a ∈ u j, a ∈ MA.hatSet P L) ∧
      x = ∑ j, b j * Q * (u j).prod  := by
  classical
  have hsc : ∀ c : ℂ, algebraMap ℂ (MA.A P (MA.DQ P)) c ∈ Submonoid.closure (MA.bddSet P L) := by
    intro c
    exact Submonoid.subset_closure (Or.inl (Or.inl (Or.inr ⟨algebraMap ℂ (M.Ty P → ℂ) c, (MA.kap P (MA.DQ P)).commutes c⟩)))
  have hB : ∀ b ∈ BB P L, ∃ (m : ℕ) (bb : Fin m → MA.A P (MA.DQ P)),
      (∀ j, bb j ∈ Submonoid.closure (MA.bddSet P L)) ∧ b = ∑ j, bb j := by
    intro b hbB
    have hb' : b ∈ Submodule.span ℂ (Submonoid.closure (MA.bddSet P L) : Set (MA.A P (MA.DQ P))) := by
      have := Algebra.adjoin_eq_span ℂ (MA.bddSet P L)
      rw [← this]
      exact hbB
    clear hbB
    induction hb' using Submodule.span_induction with
    | mem x hx => exact ⟨1, fun _ => x, fun _ => hx, by simp⟩
    | zero => exact ⟨0, Fin.elim0, fun j => j.elim0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨m1, b1, h1, e1⟩ := hx
      obtain ⟨m2, b2, h2, e2⟩ := hy
      refine ⟨m1 + m2, Fin.append b1 b2, ?_, ?_⟩
      · intro j
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · simpa using h1 i
        · simpa using h2 i
      · rw [Fin.sum_univ_add]
        simp [e1, e2]
    | smul c x _ hx =>
      obtain ⟨m, bb, h, e⟩ := hx
      refine ⟨m, fun j => algebraMap ℂ _ c * bb j, fun j => Submonoid.mul_mem _ (hsc c) (h j), ?_⟩
      rw [e, Finset.smul_sum]
      simp [Algebra.smul_def]
  unfold NFs at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b, hbB, h, hlen, hh, rfl⟩ := hy
    obtain ⟨m, bb, hbb, e⟩ := hB b hbB
    refine ⟨m, bb, fun _ => h, hbb, fun _ => ⟨hlen, fun a ha => hh a ha⟩, ?_⟩
    rw [e, Finset.sum_mul, Finset.sum_mul]
  | zero => exact ⟨0, Fin.elim0, fun j => j.elim0, fun j => j.elim0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨m1, b1, u1, h1, g1, e1⟩ := hx
    obtain ⟨m2, b2, u2, h2, g2, e2⟩ := hy
    refine ⟨m1 + m2, Fin.append b1 b2, Fin.append u1 u2, ?_, ?_, ?_⟩
    · intro j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simpa using h1 i
      · simpa using h2 i
    · intro j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simpa using g1 i
      · simpa using g2 i
    · rw [Fin.sum_univ_add]
      simp [e1, e2]
  | smul c x _ hx =>
    obtain ⟨m, bb, u, h, g, e⟩ := hx
    refine ⟨m, fun j => algebraMap ℂ _ c * bb j, u, fun j => Submonoid.mul_mem _ (hsc c) (h j), g, ?_⟩
    rw [e, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Algebra.smul_def, mul_assoc, mul_assoc, mul_assoc]

