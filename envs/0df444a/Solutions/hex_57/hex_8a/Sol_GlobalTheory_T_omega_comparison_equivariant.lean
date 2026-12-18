-- Prove2me | solution 1 for GlobalTheory.T.omega_comparison_equivariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-17T23:21:23.915199+00:00
-- url     : https://prove2.me/submissions/57bf56fe-5ad6-4ed1-96bf-bbbaaa695e8d

import Mathlib
import Definitions.hex_e9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaComparisonEquivariant
import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_63.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaComparisonEquivariantStatement
import Theorems.hex_74.hex_b4.Thm_GlobalTheory_GroupBplus_Aff_omega_pullback_intertwines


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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [IsDomain R] [CharZero R] (A : Over (Sp R)) [GrpObj A] [IsCommMonObj A] (GG : PDivGroup p R) (θ : TorsionMap A GG) (c : Pdiv.omega A →ₗ[R] GG.omega), θ.IsOmega c → ∀ (f : A ⟶ A) (g : GG ⟶ GG), IsMonHom f → θ.Intertwines f g → ∀ w w' : Pdiv.omega A, (∀ x x' : Pdiv.LieG A, x'.1 = x.1 ≫ f → w'.1 x = w.1 x') → c w' = omegaMap GG GG g (c w) := by
  first | exact @GlobalTheory.GroupBplus.Aff.omega_pullback_intertwines | exact GlobalTheory.GroupBplus.Aff.omega_pullback_intertwines | (intros; apply GlobalTheory.GroupBplus.Aff.omega_pullback_intertwines <;> assumption)
end _root_.GlobalTheory.T
