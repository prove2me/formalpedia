-- Prove2me | solution 1 for GlobalTheory.SteepMult.Filt.bracket_eNC
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:22:32.58345+00:00
-- url     : https://prove2.me/submissions/fa204f32-c003-416c-bbfa-6b78371a4cf3

import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_13.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationStableAndIncreasing
import Theorems.hex_c8.hex_05.Thm_GlobalTheory_SteepMult_Filt_comm_single_apply
import Theorems.hex_99.hex_b2.Thm_GlobalTheory_SteepMult_Filt_sameBlock_symm
import Theorems.hex_ed.hex_5f.Thm_GlobalTheory_SteepMult_Filt_sameBlock_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
noncomputable section
open GlobalTheory GlobalTheory.SteepMult GlobalTheory.SteepMult.Filt
variable {R S : ℕ}
theorem solution {Z : Mat R S} (hZ : IsKC Z) (x : NC R S) :
    Z * eNC x - eNC x * Z = ∑ y, adP Z y x • eNC y := by
  ext c d
  rw [Matrix.sum_apply]
  simp only [eNC, Eab, Matrix.smul_apply, smul_eq_mul]
  rw [comm_single_apply]
  obtain ⟨⟨a, b⟩, hab⟩ := x
  by_cases h : sameBlock c d
  · rw [Finset.sum_eq_zero]
    · simp only
      by_cases hd : d = b
      · subst hd
        have hca : ¬ sameBlock c a := fun h' => hab (sameBlock_trans (sameBlock_symm h') h)
        by_cases hc : c = a
        · subst hc; exact absurd h hab
        · simp [hZ _ _ hca, hc]
      · by_cases hc : c = a
        · subst hc
          have hbd : ¬ sameBlock b d := fun h' => hab (sameBlock_trans h (sameBlock_symm h'))
          simp [hZ _ _ hbd, hd]
        · simp [hd, hc]
    · intro y _
      have : ¬ (y.1.1 = c ∧ y.1.2 = d) := fun ⟨h1, h2⟩ => y.2 (h1 ▸ h2 ▸ h)
      simp [Matrix.single_apply, this]
  · rw [Finset.sum_eq_single ⟨(c, d), h⟩]
    · simp [adP]
    · intro y _ hy
      have : ¬ (y.1.1 = c ∧ y.1.2 = d) := fun ⟨h1, h2⟩ => hy (Subtype.ext (Prod.ext h1 h2))
      simp [Matrix.single_apply, this]
    · simp
