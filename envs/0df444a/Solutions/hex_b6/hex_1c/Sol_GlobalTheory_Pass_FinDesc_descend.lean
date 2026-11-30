-- Prove2me | solution 1 for GlobalTheory.Pass.FinDesc.descend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:57:25.322901+00:00
-- url     : https://prove2.me/submissions/7f96c73a-2274-4bcc-a492-82a55a5aedc7

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_2f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CentralIdemCoeff
import Definitions.hex_c5.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitOfClosure
import Theorems.hex_7e.hex_0c.Thm_GlobalTheory_Pass_FinDesc_cob_of_vanish
import Theorems.hex_ba.hex_f5.Thm_GlobalTheory_Pass_FinDesc_actVB_tmul
import Theorems.hex_f4.hex_77.Thm_GlobalTheory_Pass_FinDesc_actVB_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Pass GlobalTheory.Pass.FinDesc
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open Polynomial Module TensorProduct GlobalTheory.Pass
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL O : Type} [Field LL] [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL] [IsTopologicalRing LL]
omit [TopologicalSpace G] [TopologicalSpace LL] [IsTopologicalRing LL]
namespace GlobalTheory.Pass.FinDesc
theorem _root_.solution [CharZero LL] (H : Subgroup G) [H.FiniteIndex]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V) (f : G → V) (hf : ∀ g h, f (g * h) = f g + ρ g (f h)) (y : V ⊗[Qp] B)
    (hy : ∀ g ∈ H, f g ⊗ₜ[Qp] (1 : B) = actVB PD ρ g y - y) :
    ∃ z : V ⊗[Qp] B, ∀ g, f g ⊗ₜ[Qp] (1 : B) = actVB PD ρ g z - z := by
  obtain ⟨w, hw⟩ := cob_of_vanish H (actVB PD ρ)
    (fun g => f g ⊗ₜ[Qp] (1 : B) - (actVB PD ρ g y - y))
    (fun g k => by
      rw [hf, actVB_mul, add_tmul, map_sub, map_sub, actVB_tmul, map_one]
      abel)
    (fun g hg => sub_eq_zero.2 (hy g hg))
  refine ⟨w + y, fun g => ?_⟩
  rw [map_add, sub_eq_iff_eq_add.1 (hw g)]
  abel
end GlobalTheory.Pass.FinDesc
