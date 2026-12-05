-- Prove2me | solution 1 for GlobalTheory.TopExt.mem_hat_sum
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:12:07.745498+00:00
-- url     : https://prove2.me/submissions/ed8a6d6d-802b-405a-a2fb-3e4da104bcf1

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_1e.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridTopVertexFramePointTransportLattice
import Theorems.hex_19.hex_2c.Thm_GlobalTheory_TopExt_hat_mulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TopExt
open Formalism.UG GlobalTheory.AutFunCounterexample
variable {D : D7} {A B : HSp D}
local notation "σ" => (D.sp.cm.sig : D.host.E →+* D.host.E)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "ιf" => inclE (F := F) (E := E) (Formalism.L2.Herm.Af F)
local notation "hat" => Formalism.L2.Herm.hatL (F := F) (E := E)
variable {n k c : ℕ} {M : Matrix (Fin n) (Fin k) E} {a : Matrix (Fin n) (Fin c) E} {Q : Matrix (Fin k) (Fin n) E}
  {C : Matrix (Fin c) (Fin n) E}
theorem solution (QM : Q * M = 1) (Qa : Q * a = 0) (CM : C * M = 0) (Ca : C * a = 1)
    (sp : M.map ιf * Q.map ιf + a.map ιf * C.map ιf = 1) {Λ : Submodule (𝓞 E) (Fin k → E)}
    {Λ₁ : Submodule (𝓞 E) (Fin c → E)} {Λs : Submodule (𝓞 E) (Fin n → E)}
    (hs : ∀ x, x ∈ Λs ↔ ∃ y ∈ Λ, ∃ u ∈ Λ₁, x = M *ᵥ y + a *ᵥ u) (v) :
    v ∈ hat Λs ↔ Q.map ιf *ᵥ v ∈ hat Λ ∧ C.map ιf *ᵥ v ∈ hat Λ₁ := by
  constructor
  · intro hv
    refine ⟨hat_mulVec _ ?_ hv, hat_mulVec _ ?_ hv⟩
    · intro x hx
      obtain ⟨y, hy, u, -, rfl⟩ := (hs x).1 hx
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, QM, Qa, Matrix.one_mulVec,
        Matrix.zero_mulVec, add_zero]
      exact hy
    · intro x hx
      obtain ⟨y, -, u, hu, rfl⟩ := (hs x).1 hx
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, CM, Ca, Matrix.one_mulVec,
        Matrix.zero_mulVec, zero_add]
      exact hu
  · rintro ⟨h1, h2⟩
    have e : v = M.map ιf *ᵥ (Q.map ιf *ᵥ v) + a.map ιf *ᵥ (C.map ιf *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, sp, Matrix.one_mulVec]
    rw [e]
    refine add_mem (hat_mulVec _ ?_ h1) (hat_mulVec _ ?_ h2)
    · intro y hy
      exact (hs _).2 ⟨y, hy, 0, zero_mem _, by simp⟩
    · intro u hu
      exact (hs _).2 ⟨0, zero_mem _, u, hu, by simp⟩
