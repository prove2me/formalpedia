-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.jetT_qminor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:19:43.170979+00:00
-- url     : https://prove2.me/submissions/da97d785-fbc5-450e-9ceb-e1945c9fb326

import Definitions.hex_fb.hex_be.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCLRadTCut
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_d9.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCLRadTJet
import Theorems.hex_fd.hex_14.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_jetT_zero
import Theorems.hex_1e.hex_83.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_jetT_add
import Theorems.hex_97.hex_be.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_jetT_smul
import Theorems.hex_0b.hex_de.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_jetT_Top
import Theorems.hex_36.hex_97.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_jetT_foldr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
theorem _root_.solution {N t : ℕ} {f : Q.Mx k r → E} {g₀ : Q.Mx k r} (c d : Fin t → Fin (Q.mdim k r (Fin.last r)))
    (u : ℂ) (h : ZJ k r (N + t) f g₀) :
    ZJ k r N (qminorOp (Q.EH k r) (Q.posL k r (Fin.last r) ∘ c) (Q.posL k r (Fin.last r) ∘ d) u f) g₀ := by
  have hG : ∀ σ : Equiv.Perm (Fin t), ZJ k r N
      ((((Equiv.Perm.sign σ : ℤ) : ℂ) •
        (List.ofFn fun i : Fin t => Top (Q.EH k r) (u - ((i : ℕ) : ℂ))
          ((Q.posL k r (Fin.last r) ∘ c) (σ i)) ((Q.posL k r (Fin.last r) ∘ d) i)).foldr
          (fun T h => T h) f)) g₀ := by
    intro σ
    apply jetT_smul
    apply jetT_foldr
    · intro T hT N' h'' h'
      rw [List.mem_ofFn] at hT
      obtain ⟨i, rfl⟩ := hT
      exact jetT_Top _ (c (σ i)) (d i) h'
    · rwa [List.length_ofFn]
  have hsum : ∀ s : Finset (Equiv.Perm (Fin t)), ZJ k r N (∑ σ ∈ s, ((((Equiv.Perm.sign σ : ℤ) : ℂ) •
        (List.ofFn fun i : Fin t => Top (Q.EH k r) (u - ((i : ℕ) : ℂ))
          ((Q.posL k r (Fin.last r) ∘ c) (σ i)) ((Q.posL k r (Fin.last r) ∘ d) i)).foldr
          (fun T h => T h) f))) g₀ := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · rw [Finset.sum_empty]
      exact jetT_zero
    · intro σ s hσ ih
      rw [Finset.sum_insert hσ]
      exact jetT_add (hG σ) ih
  exact hsum Finset.univ
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
