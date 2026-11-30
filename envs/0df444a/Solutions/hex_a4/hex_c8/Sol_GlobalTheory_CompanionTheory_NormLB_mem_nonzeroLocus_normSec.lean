-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NormLB.mem_nonzeroLocus_normSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:33:29.740967+00:00
-- url     : https://prove2.me/submissions/96a92e61-a376-4187-8e12-94cd938c8955

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_02.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NormLineBundleDescent
import Theorems.hex_17.hex_4d.Thm_GlobalTheory_CompanionTheory_NormLB_Frame_mem_basicOpen_fn
import Theorems.hex_47.hex_b3.Thm_GlobalTheory_LBGerm_isUnit_gs_iff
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormLB
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.LBGerm
variable {X Y : Scheme.{0}} {L : LB X} {W W' : X.Opens}
variable (q : X ⟶ Y) (N : ∀ V : Y.Opens, Γ(X, q ⁻¹ᵁ V) →* Γ(Y, V))
variable {q N}
namespace GlobalTheory.CompanionTheory.NormLB
theorem _root_.solution (hN : NormRes q N)
    (hB : ∀ (V : Y.Opens) (a : Γ(X, q ⁻¹ᵁ V)) (y : Y), y ∈ V →
      (y ∈ Y.basicOpen (N V a) ↔ ∀ x : X, q x = y → x ∈ X.basicOpen a))
    (hL : L.IsLB) (hc : ∀ y : Y, ∃ c : (normLB q N hL).ι, y ∈ c.1) {n : ℕ} (s : (lbPow L n).Sec) (y : Y) :
    y ∈ nonzeroLocus (normSec hN hL s) ↔ ∀ x : X, q x = y → x ∈ nonzeroLocus s := by
  obtain ⟨c, hy⟩ := hc y
  have hJ : y ∈ powChart (normLB q N hL) fun _ => c := mem_powChart.2 hy
  rw [mem_nonzeroLocus_iff_powFn _ hJ]
  have e : gs (𝟙 Y) y _ (powFn (normSec hN hL s) fun _ => c) = gs (𝟙 Y) y c.1 (N c.1 (c.2.fn hL s)) :=
    gs_res _ y _ hJ _
  rw [e, isUnit_gs_iff (𝟙 Y) y c.1 hy, show (𝟙 Y) y = y from rfl, hB c.1 _ y hy]
  refine forall_congr' fun x => imp_congr_right fun hx => ?_
  exact c.2.mem_basicOpen_fn hL s (show q x ∈ c.1 from hx ▸ hy)
end GlobalTheory.CompanionTheory.NormLB
