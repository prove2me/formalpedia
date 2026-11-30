-- Prove2me | solution 1 for not_compactSpace_NNReal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:38:26.550805+00:00
-- url     : https://prove2.me/submissions/aa6da3a0-a6f5-49b9-9a58-5d01dae8700b

import Mathlib
import Definitions.hex_61.hex_e4.Def_OneMfld_Noncompact
import Theorems.hex_fc.hex_1d.Thm_not_isCompact_Ici_zero_real

set_option autoImplicit true
open Set
theorem _root_.solution : ¬ CompactSpace NNReal := by
  intro h
  -- Use the assumed instance `CompactSpace NNReal`.
  have : CompactSpace NNReal := h

  -- The whole space is compact.
  have hK : IsCompact (univ : Set NNReal) := isCompact_univ

  -- Consider the inclusion `NNReal → ℝ`.
  have hImage :
      IsCompact ((fun x : NNReal => (x : ℝ)) '' (univ : Set NNReal)) :=
    hK.image (by
      -- continuity of the inclusion
      simpa using NNReal.continuous_coe)

  -- Identify the image with `[0, ∞)` as a subset of ℝ.
  have hImage_eq : ((fun x : NNReal => (x : ℝ)) '' (univ : Set NNReal))
                    = Ici (0 : ℝ) := by
    ext x; constructor
    · -- forward direction: any `x = ↑y` with y ≥ 0 lies in `[0,∞)`
      rintro ⟨y, -, rfl⟩
      exact y.coe_nonneg
    · -- backward: any real x ≥ 0 comes from some nnreal y with y.val = x
      intro hx
      exact ⟨NNReal.mk x hx, trivial, rfl⟩

  have hIci0 : IsCompact (Ici (0 : ℝ)) := by
    simpa [hImage_eq] using hImage

  -- Contradiction with the previous lemma.
  exact not_isCompact_Ici_zero_real hIci0
