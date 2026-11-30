-- Prove2me | solution 1 for GlobalTheory.T.shear_orbit_box_finite_of_isSmooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:15:49.538215+00:00
-- url     : https://prove2.me/submissions/b430c83e-5208-4a4e-bde4-d80f708086af

import Mathlib
import Definitions.hex_b0.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearOrbitFinite
import Definitions.hex_a6.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearGL
import Definitions.hex_65.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearOrbitFiniteStatement
import Theorems.hex_35.hex_c1.Thm_GlobalTheory_CompanionTheory_MirPair_ShearOrbit_shear_orbit_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZSeg GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.CompanionTheory.MirFourier GlobalTheory.CompanionTheory.BZOnto.PerpSmall ValuativeRel Zc
open scoped Topology
open GlobalTheory.CompanionTheory.MirPair
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (T : Representation ℂ (Mir k (n + 1)) V), IsSmooth T → ∀ (v : V) (r : kˣ), valuation k (r : k) < 1 → ((fun b => T (levi k (n + 1) (shearGL n b)) v) '' (box (n + 1) r : Set (Fin (n + 1) → k))).Finite := by
  first | exact @GlobalTheory.CompanionTheory.MirPair.ShearOrbit.shear_orbit_finite | exact GlobalTheory.CompanionTheory.MirPair.ShearOrbit.shear_orbit_finite | (intros; apply GlobalTheory.CompanionTheory.MirPair.ShearOrbit.shear_orbit_finite <;> assumption)
end _root_.GlobalTheory.T
