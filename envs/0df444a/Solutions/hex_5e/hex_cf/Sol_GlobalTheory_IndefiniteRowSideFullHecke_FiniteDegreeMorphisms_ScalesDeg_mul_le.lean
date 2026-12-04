-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.FiniteDegreeMorphisms.ScalesDeg.mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:22:17.740979+00:00
-- url     : https://prove2.me/submissions/fc92f2f3-e779-4d88-820e-448c3e2837ae

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_e3.hex_46.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FiniteDegreeMorphisms
import Theorems.hex_9f.hex_94.Thm_GlobalTheory_VB_IsCohSub_deg_mem
import Theorems.hex_e7.hex_87.Thm_GlobalTheory_VB_IsMaxSubDeg_exists_isCohSub
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback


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
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh (IsFiniteQC)
open GlobalTheory.VB
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.FiniteDegreeMorphisms
open ProjSpace ProjCoh
variable {k : Type} [Field k] {C C' : Scheme.{0}} [Algebra k Γ(C, ⊤)] [IsIntegral C]
  [Algebra k Γ(C', ⊤)] [IsIntegral C']
namespace GlobalTheory.IndefiniteRowSideFullHecke.FiniteDegreeMorphisms
namespace ScalesDeg
theorem _root_.solution {π : C' ⟶ C} {m : ℕ} (h : ScalesDeg k π m) {E : C.Modules} {r : ℕ}
    (hE : IsVB E r) {P P' : ℤ} (hP : IsMaxSubDeg k E P)
    (hP' : IsMaxSubDeg k ((Scheme.Modules.pullback π).obj E) P') : m * P ≤ P' := by
  obtain ⟨G, i, hi, rfl⟩ := hP.exists_isCohSub
  obtain ⟨h₁, h₂⟩ := (h E r hE).2 G i hi
  rw [← h₂]
  exact hP'.2 h₁.deg_mem
end ScalesDeg
end GlobalTheory.IndefiniteRowSideFullHecke.FiniteDegreeMorphisms
