-- Prove2me | solution 1 for GlobalTheory.SiegelSet.Model.isCuspidal_of_empty
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:30:19.579499+00:00
-- url     : https://prove2.me/submissions/597601f7-1458-4b9b-a857-b74bba60f744

import Mathlib
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_b2.hex_67.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCuspidalNeZero_8aff89994d7c1409
import Theorems.hex_61.hex_5e.Thm_GlobalTheory_SiegelSet_gram_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal Pointwise
open GlobalTheory GlobalTheory.SiegelSet GlobalTheory.SiegelSet.Model
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ}
theorem solution {X Y : Matrix (Fin n) (Fin 0) E} (hW : IsWittFrame σ J X Y) (φ : GAd σ J → ℂ) :
    IsCuspidal σ J φ := by
  rintro r C ⟨hr, hC, h0⟩
  have h1 := (gram_apply (σ := σ) (J := J) C C ⟨0, hr⟩ ⟨0, hr⟩).symm.trans (congrFun (congrFun h0 _) _)
  refine absurd (hW.aniso (Cᵀ ⟨0, hr⟩) (Subsingleton.elim _ _) (Subsingleton.elim _ _) ?_) (hC.ne_zero _)
  refine Eq.trans ?_ h1
  simp only [hE, Formalism.UG.hform, toLinearMapₛₗ₂'_apply, smul_eq_mul, RingHom.id_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
