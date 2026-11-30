-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HopfC.Wedge.iter_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:57:05.000957+00:00
-- url     : https://prove2.me/submissions/1e1260eb-66c7-4c48-89b3-42ddb21f773a

import Mathlib
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_f8.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionLoweringDerivationFormula
import Theorems.hex_34.hex_9f.Thm_GlobalTheory_CompanionTheory_HopfC_Wedge_tau_iter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
    (hτ : ∀ n x z, τ (n + 2) (L (n + 1) x z) = L (n + 1) x (τ (n + 1) z))
    {c : H 2} (hc : τ 2 c = c) (s : List (H 1)) {l : Module.Dual R (H 1)} {x : H 1} (hx : l x = 1) :
    iter L c s = D (s.length + 2) l (iter L c (x :: s)) +
      L (s.length + 1) x (D (s.length + 1) l (iter L c s)) := by
  have h1 : D (s.length + 2) l (GlobalTheory.CompanionTheory.HopfC.Wedge.iter L c (x :: s)) =
      GlobalTheory.CompanionTheory.HopfC.Wedge.iter L c s - L (s.length + 1) x (D (s.length + 1) l (GlobalTheory.CompanionTheory.HopfC.Wedge.iter L c s)) := by
    show D (s.length + 1 + 1) l (L (s.length + 1 + 1) x (GlobalTheory.CompanionTheory.HopfC.Wedge.iter L c s)) = _
    rw [hD, hx, one_smul]
    congr 1
    exact GlobalTheory.CompanionTheory.HopfC.Wedge.tau_iter hτ hc s
  rw [h1, sub_add_cancel]
end GlobalTheory.CompanionTheory.HopfC.Wedge
