-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JW.SpPhi.single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:42:40.149024+00:00
-- url     : https://prove2.me/submissions/389ff48d-ee66-4ebe-b831-ee2e162ea506

import Definitions.hex_51.hex_7d.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_OneAddPowSubOne
import Definitions.hex_f7.hex_f6.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_QPowInj
import Theorems.hex_ba.hex_d4.Thm_Formalism_RepresentationBoundsCohomology_JW_SpPhi_add
import Theorems.hex_16.hex_07.Thm_Formalism_RepresentationBoundsCohomology_JW_SpPhi_zero
import Theorems.hex_2c.hex_f8.Thm_Formalism_RepresentationBoundsCohomology_JW_SpPhi_ofN
import Theorems.hex_60.hex_04.Thm_Formalism_RepresentationBoundsCohomology_JW_SpPhi_smulA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JW
open Matrix Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {S : HidaSetting O A} {ι : Type}
  {pr : Equiv.Perm ι} {D : Type} [AddCommGroup D] [Module A D] [Module O D] [IsScalarTower O A D]
  {W : NData S ι pr D} {As : Type} [CommRing As] {jS : As →+* (ι → A)} {r : ℕ}
namespace Formalism.RepresentationBoundsCohomology.JW
namespace SpPhi
theorem _root_.solution [DecidableEq ι] (φs : As →+* As)
    (hφs : ∀ a i, jS (φs a) i = S.φ (jS a (pr i)))
    (hG : GenO O jS) {b : Fin r → ι → D} (hb : BasisN W jS b) (i : ι) (z : D)
    (hz : z ∈ Submodule.span A (W.φ i '' (W.N (pr i) : Set D))) :
    SpPhi W jS b (Pi.single i z) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨y, hy, rfl⟩ := hz
    have : (Pi.single i (W.φ i y) : ι → D) = Phi W (Pi.single (pr i) y) := by
      funext i'
      by_cases hi : i' = i
      · subst hi
        simp [Phi]
      · have : pr i' ≠ pr i := fun h => hi (pr.injective h)
        simp [Phi, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne this]
    rw [this]
    refine SpPhi.ofN φs hφs hb fun i' => ?_
    by_cases hi : i' = pr i
    · subst hi
      simpa using hy
    · rw [Pi.single_eq_of_ne hi]
      exact (W.N i').zero_mem
  | zero => rw [Pi.single_zero]; exact SpPhi.zero
  | add x y _ _ hx hy => rw [Pi.single_add]; exact hx.add hy
  | smul a x _ hx =>
    have : (Pi.single i (a • x) : ι → D) = (fun _ => a : ι → A) • Pi.single i x := by
      funext i'
      by_cases hi : i' = i
      · subst hi
        simp
      · simp [Pi.single_eq_of_ne hi]
    rw [this]
    exact SpPhi.smulA φs hφs hG hb _ hx
end SpPhi
end Formalism.RepresentationBoundsCohomology.JW
