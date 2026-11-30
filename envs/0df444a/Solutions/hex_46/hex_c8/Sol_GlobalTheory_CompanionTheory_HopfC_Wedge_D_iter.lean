-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HopfC.Wedge.D_iter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:42:16.873249+00:00
-- url     : https://prove2.me/submissions/30441c94-76ac-41d8-af64-58fc51c59bbe

import Mathlib
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_f8.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionLoweringDerivationFormula
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.HopfC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC GlobalTheory.CompanionTheory.HopfC.Wedge
variable {R : Type} [CommRing R] {H : ℕ → Type} [∀ n, AddCommGroup (H n)] [∀ n, Module R (H n)]
variable {L : ∀ n, H 1 →ₗ[R] H n →ₗ[R] H (n + 1)}
  {D : ∀ n, Module.Dual R (H 1) → H (n + 1) →ₗ[R] H n} {τ : ∀ n, H n →ₗ[R] H n}
namespace GlobalTheory.CompanionTheory.HopfC.Wedge
theorem _root_.solution (hD : ∀ n l x z, D (n + 1) l (L (n + 1) x z) = l x • τ (n + 1) z - L n x (D n l z))
    {l : Module.Dual R (H 1)} {c : H 2} (hc : D 1 l c = 0) (s : List (H 1))
    (hs : ∀ y ∈ s, l y = 0) : D (s.length + 1) l (iter L c s) = 0 := by
  induction s with
  | nil => exact hc
  | cons x xs ih =>
    have hx : l x = 0 := hs x (by simp)
    have hxs : ∀ y ∈ xs, l y = 0 := fun y hy => hs y (by simp [hy])
    show D (xs.length + 1 + 1) l (L (xs.length + 1 + 1) x (GlobalTheory.CompanionTheory.HopfC.Wedge.iter L c xs)) = 0
    rw [hD]
    simp [hx, ih hxs]
end GlobalTheory.CompanionTheory.HopfC.Wedge
