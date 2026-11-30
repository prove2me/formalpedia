-- Prove2me | solution 1 for BN.isCompletelyPositive_M_Xconfig_sorted
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:54:16.226905+00:00
-- url     : https://prove2.me/submissions/1d53dd32-f88e-4f8e-961b-1d87f46b9479

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
import Theorems.hex_a9.hex_d2.Thm_BN_isCompletelyPositive_M_iff_submatrix
import Theorems.hex_7e.hex_4b.Thm_BN_Xconfig_unperm
import Theorems.hex_ab.hex_83.Thm_BN_Xconfig_isSymm
import Theorems.hex_a2.hex_3b.Thm_BN_isCompletelyPositive_M_Xconfig
import Theorems.hex_19.hex_60.Thm_BN_isCompletelyPositive_M_Xconfig_of_p_eq_zero
import Theorems.hex_f6.hex_ef.Thm_P2M_BN_config__nonneg_710e537e0a91
import Theorems.hex_fe.hex_e6.Thm_P2M_BN_isCompletelyPositive_M_Xconfig_of_config__eq_zero_619deeaa3fd2


set_option autoImplicit true
open Matrix Filter
open scoped Matrix Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 400000
namespace BN
theorem _root_.solution {k p : ℕ} [NeZero k]
    (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) (hs : ∀ i, 0 < s i)
    (ht : ∀ i, 0 < t i) (hρ : ∀ j, 0 < ρ j) (hx : ∀ j, 0 ≤ x j) :
    IsCompletelyPositive (M (Xconfig s t ρ x)) := by
  let σ := Tuple.sort t
  let s' := s ∘ σ
  let t' := t ∘ σ
  have hs' : ∀ i, 0 < s' i := fun i => hs _
  have ht' : ∀ i, 0 < t' i := fun i => ht _
  have hmono : Monotone t' := Tuple.monotone_sort t
  have hCP : IsCompletelyPositive (M (Xconfig s' t' ρ x)) := by
    by_cases hp : p = 0
    · subst hp
      exact isCompletelyPositive_M_Xconfig_of_p_eq_zero s' t' ρ x hs' ht' hmono
    · have hγnn := configγ_nonneg s' t' hρ x hs'
      rcases hγnn.eq_or_lt with hγ0 | hγpos
      · exact isCompletelyPositive_M_Xconfig_of_configγ_eq_zero s' t' ρ x
          hs' ht' hmono hρ hx hγ0.symm
      · exact isCompletelyPositive_M_Xconfig s' t' ρ x hs' ht' hmono hρ hx hγpos
  have he : Function.Injective ((permIdx (p := p) σ).symm : ConfigIdx k p → ConfigIdx k p) :=
    Equiv.injective _
  have hzero : ∀ α, α ∉ Set.range ((permIdx (p := p) σ).symm : ConfigIdx k p → ConfigIdx k p) →
      ∀ β, Xconfig s' t' ρ x α β = 0 := by
    intro α hα
    exact (hα ⟨permIdx σ α, Equiv.symm_apply_apply _ _⟩).elim
  rw [Xconfig_unperm s t ρ x σ]
  exact (isCompletelyPositive_M_iff_submatrix (n := ConfigIdx k p)
      (Xconfig_isSymm s' t' ρ x) he hzero).mp hCP
end BN
