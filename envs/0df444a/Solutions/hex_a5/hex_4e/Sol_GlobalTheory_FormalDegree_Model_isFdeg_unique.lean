-- Prove2me | solution 1 for GlobalTheory.FormalDegree.Model.isFdeg_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:01:40.411398+00:00
-- url     : https://prove2.me/submissions/2c89d5d9-4df5-44e7-b734-336bc119210c

import Mathlib
import Definitions.hex_f4.hex_49.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__SubmatrixMemUJsetIff_2a19d0d76c348cec
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_c7.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__UnitaryOneOneChambers_bcbffca318838353
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S MeasureTheory Matrix
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.FormalDegree GlobalTheory.FormalDegree.Model
namespace GlobalTheory.FormalDegree.Model
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} {μ : Measure (Formalism.REAL.UJ ε)} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Nontrivial H] {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {d d' : ℝ}
    (h : IsFdeg μ σ d) (h' : IsFdeg μ σ d') : d = d' := by
  obtain ⟨e, he⟩ := exists_ne (0 : H)
  have h1 := (h.2 e e e e).2.symm.trans (h'.2 e e e e).2
  have h2 : ⟪e, e⟫_ℂ ≠ 0 := inner_self_ne_zero.2 he
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast h.1.ne'
  have hd' : (d' : ℂ) ≠ 0 := by exact_mod_cast h'.1.ne'
  rw [div_eq_div_iff hd hd'] at h1
  exact_mod_cast (mul_left_cancel₀ (mul_ne_zero h2 h2) h1).symm
end GlobalTheory.FormalDegree.Model
