-- Prove2me | solution 1 for PositivityTheory.Xgn.dual_lattice_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:49:43.839942+00:00
-- url     : https://prove2.me/submissions/1631445f-c201-4f64-9b5a-bb0437f62f0a

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_b2.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AffineHilbertIdealSheafOfQuotientIdealTop
import Definitions.hex_57.hex_e0.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_DualLatticeFamily
import Theorems.hex_97.hex_5c.Thm_PositivityTheory_Xgn_DualLatticeFamily_mem_dotDual
import Theorems.hex_cc.hex_d4.Thm_PositivityTheory_Xgn_DualLatticeFamily_dotB_bij
import Theorems.hex_ff.hex_30.Thm_PositivityTheory_Xgn_DualLatticeFamily_overlap
import Theorems.hex_c0.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_Num_DualLattice_locFree_dual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory.Xgn.DualLatticeFamily
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (O : Type) [CommRing O] (Ω : Type) [Field Ω] [Algebra O Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (r : ℕ) (Γ : (∀ k, J k) → AddSubgroup (Fin r → Ω)), IsLatFamily O y Γ → (∀ c, mseg y c ≠ 0 → LocFree (chartRing O (mseg y) c) r (Γ c)) → IsLatFamily O y (fun c => dotDual (chartRing O (mseg y) c) (Γ c)) ∧ ∀ c, mseg y c ≠ 0 → LocFree (chartRing O (mseg y) c) r (dotDual (chartRing O (mseg y) c) (Γ c)) := by
  intro O _ Ω _ _ K _ J _ y r Γ hΓ hL
  refine ⟨⟨fun s _ a ha w hw => ?_, fun s t hs ht w hw => ?_⟩, fun c hc => ?_⟩
  · refine (mem_dotDual _ _ _).2 fun l hl => ?_
    rw [dotProduct_smul, smul_eq_mul]
    exact mul_mem ha ((mem_dotDual _ _ _).1 hw l hl)
  · exact overlap (mseg y) s t hs ht (Γ s) (Γ t) (hΓ.2 t s ht hs) (hL t ht) w hw
  · exact (GlobalTheory.CompanionTheory.Ar.Num.DualLattice.locFree_dual _ (dotB Ω r) (dotB_bij Ω r) r (Γ c) _ (hL c hc)
      fun w => mem_dotDual _ _ w).1
end PositivityTheory.Xgn
