-- Prove2me | solution 1 for GlobalTheory.ShFam.Hor.LogCh.map_nsmul_eq_pow
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T02:35:19.67502+00:00
-- url     : https://prove2.me/submissions/ed8b91f0-0738-4a40-938f-94544f9381ab

import Mathlib
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_b3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLatBasisZero
import Definitions.hex_3b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFramedChartExponentialToroidalModelStatement
import Definitions.hex_32.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicLatticeBasisPunctPolydiscCoverPStatement
import Definitions.hex_bf.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentialKernelLatticeRiemannFormOffBoundaryStatement
import Definitions.hex_a1.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CubicalWeilPairingTorsionConstHolomorphicFamilyStatement
import Definitions.hex_78.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsToricTorsionCubicalWeilOneComplexPointStatement
import Definitions.hex_a7.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionCountThroughExponentialLatticeKernelStatement
import Definitions.hex_5c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentialKernelsIsHolomorphicLatticeFamilyStatement
import Definitions.hex_2a.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsDifferentiableOnTransfer
import Definitions.hex_bc.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentialChartAtPoint
import Theorems.hex_53.hex_df.Thm_GlobalTheory_RaisedDescends_map_nsmul_eq_pow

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open GlobalTheory.ShFam.Hor.LogCh
open scoped Matrix CategoryTheory.Obj Topology
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh
theorem _root_.solution {g : ℕ} {Q : Type} [Monoid Q] (f : (Fin g → ℂ) → Q) (hf : ∀ v w, f (v + w) = f v * f w)
    (h0 : f 0 = 1) (N : ℕ) (u : Fin g → ℂ) : f ((N : ℂ) • u) = f u ^ N := by
  induction N with
  | zero => simp [h0]
  | succ N ih => rw [Nat.cast_succ, add_smul, one_smul, hf, ih, pow_succ]
