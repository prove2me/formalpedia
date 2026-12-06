-- Prove2me | solution 2 for GlobalTheory.SpanIsot.proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T20:45:23.471621+00:00
-- url     : https://prove2.me/submissions/e3a5d98a-03b6-4a58-bde5-1795c4dcac7a

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_3c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFiniteClass
import Definitions.hex_96.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothAdmissibleUnitaryMemSupIsotypicParts
import Theorems.hex_12.hex_6f.Thm_GlobalTheory_SpanIsot_inner_rho_left
import Theorems.hex_b3.hex_28.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_exists_proj
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_56.hex_f4.Thm_GlobalTheory_IsotOrth_exists_proj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.SpanIsot
variable {G : Type} [Group G] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable (ρ : G →* Module.End ℂ V) (hunit : ∀ g x y, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y)
variable (K : Subgroup G) (F : Submodule ℂ V) [FiniteDimensional ℂ F]
  (hF : ∀ v, v ∈ F ↔ ∀ k ∈ K, ρ k v = v)
  (horb : ∀ y, ((fun k : G => ρ k y) '' (K : Set G)).Finite)
include hunit hF horb
namespace GlobalTheory.SpanIsot
theorem _root_.solution {U : Submodule ℂ V} (hU : Stab ρ U) {x : V} (hx : x ∈ F) :
    ∃ u ∈ U ⊓ F, ∀ y ∈ U, inner ℂ (x - u) y = 0 := by
  haveI : FiniteDimensional ℂ ↥(U ⊓ F) := Submodule.finiteDimensional_of_le inf_le_right
  obtain ⟨u, huU, hu⟩ := GlobalTheory.IsotOrth.exists_proj ρ hunit K U (U ⊓ F) hU inf_le_left
    (fun w hw k hk => (hF w).1 hw.2 k hk) (fun w hw hfix => ⟨hw, (hF w).2 hfix⟩)
    (fun y _ => horb y) x ((hF x).1 hx)
  refine ⟨u, ⟨huU, (hF u).2 fun k hk => ?_⟩, hu⟩
  have h1 : ∀ y ∈ U, inner ℂ (x - ρ k u) y = 0 := by
    intro y hy
    have : x - ρ k u = ρ k (x - u) := by rw [map_sub, (hF x).1 hx k hk]
    rw [this, inner_rho_left ρ hunit]
    exact hu _ (hU _ _ hy)
  have h2 : ∀ y ∈ U, inner ℂ (u - ρ k u) y = 0 := by
    intro y hy
    have : u - ρ k u = (x - ρ k u) - (x - u) := by abel
    rw [this, inner_sub_left, h1 y hy, hu y hy, sub_zero]
  have h3 := inner_self_eq_zero.1 (h2 _ (U.sub_mem huU (hU k u huU)))
  exact (sub_eq_zero.1 h3).symm
end GlobalTheory.SpanIsot
