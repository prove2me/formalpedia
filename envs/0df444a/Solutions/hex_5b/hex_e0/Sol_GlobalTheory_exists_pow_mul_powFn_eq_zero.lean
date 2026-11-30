-- Prove2me | solution 1 for GlobalTheory.exists_pow_mul_powFn_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:06:04.618281+00:00
-- url     : https://prove2.me/submissions/15605308-2672-4d0b-a3a8-57bc7382dfbb

import Mathlib
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Theorems.hex_17.hex_f8.Thm_GlobalTheory_exists_finite_affine_refinement
import Theorems.hex_b8.hex_08.Thm_GlobalTheory_exists_pow_mul_gs_eq_zero
import Theorems.hex_64.hex_aa.Thm_GlobalTheory_LBGerm_gs_pow
import Theorems.hex_45.hex_10.Thm_GlobalTheory_LBGerm_gs_zero
import Theorems.hex_47.hex_b3.Thm_GlobalTheory_LBGerm_isUnit_gs_iff
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
import Theorems.hex_7f.hex_76.Thm_GlobalTheory_mem_nonzeroLocus_iff_powFn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open LBGerm
variable {X : Scheme.{0}}
variable {L : LB X} {m n : ℕ}
namespace GlobalTheory
theorem _root_.solution [CompactSpace X] (hL : L.IsLB) (s : (lbPow L n).Sec) (u : (lbPow L m).Sec)
    (h : ∀ J, resG X (inf_le_right : nonzeroLocus s ⊓ powChart L J ≤ powChart L J) (powFn u J) = 0) :
    ∃ k : ℕ, ∀ J, powFn s J ^ k * powFn u J = 0 := by
  obtain ⟨α, _, W, J, hWa, hW, hc⟩ : ∃ (α : Type) (_ : Fintype α) (W : α → X.Opens) (J : α → PUnit → L.ι),
      (∀ a, IsAffineOpen (W a)) ∧ (∀ a, W a ≤ powChart L (J a)) ∧ ∀ y : X, ∃ a, y ∈ W a :=
    exists_finite_affine_refinement (isLB_lbPow hL 0)
  have step : ∀ a, ∃ e : ℕ, ∀ y ∈ W a,
      gs (𝟙 X) y _ (powFn s (J a)) ^ e * gs (𝟙 X) y _ (powFn u (J a)) = 0 := fun a => by
    obtain ⟨e, he⟩ := exists_pow_mul_gs_eq_zero (hWa a).isCompact (resG X (hW a) (powFn s (J a)))
      (resG X (hW a) (powFn u (J a))) fun y hy => by
        have hy₁ : y ∈ W a := X.basicOpen_le _ hy
        have hs := (isUnit_gs_iff (𝟙 X) y _ hy₁ _).2 hy
        rw [gs_res _ y _ hy₁, ← mem_nonzeroLocus_iff_powFn s (hW a hy₁)] at hs
        have hy₂ : y ∈ nonzeroLocus s ⊓ powChart L (J a) := ⟨hs, hW a hy₁⟩
        have e := congrArg (gs (𝟙 X) y _) (h (J a))
        rw [gs_res _ y _ hy₂, gs_zero _ y _ hy₂] at e
        rw [gs_res _ y _ hy₁, e]
    refine ⟨e, fun y hy => ?_⟩
    have := he y hy
    rwa [gs_res _ y _ hy, gs_res _ y _ hy] at this
  choose e he using step
  refine ⟨Finset.univ.sup e, fun I => fn_ext fun y hy => ?_⟩
  obtain ⟨a, ha⟩ := hc y
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := e) (Finset.mem_univ a))
  rw [gs_mul _ y _ hy, gs_pow _ y _ hy, gs_zero _ y _ hy, gs_powFn_compat s (𝟙 X) y I (J a) hy (hW a ha),
    gs_powFn_compat u (𝟙 X) y I (J a) hy (hW a ha), hd]
  have e₁ := he a y ha
  generalize gs (𝟙 X) y _ (powFn s (J a)) = σ at e₁ ⊢
  generalize gs (𝟙 X) y _ (powFn u (J a)) = υ at e₁ ⊢
  generalize Units.val (gm (𝟙 X) y _ (L.g (I PUnit.unit) (J a PUnit.unit))) = γ
  linear_combination (γ ^ (n * (e a + d)) * γ ^ m * σ ^ d) * e₁
end GlobalTheory
