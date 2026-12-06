-- Prove2me | solution 1 for P2M_GlobalTheory_EnvCommLie_envRepAll___mem_0728fb48fca3
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:32:13.70916+00:00
-- url     : https://prove2.me/submissions/9bd48a02-22f2-4609-af7d-a738914fd239

import Mathlib
import Definitions.hex_5d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvRepAllEnvIncl
import Definitions.hex_8a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RightDerivativeAlongLieSmoothAndLinear
import Definitions.hex_8b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvelopingActionCommutesTranslation
import Theorems.hex_a0.hex_ff.Thm_P2M_GlobalTheory_EnvCommLie_envRepAll___of_tmul_52da2c96cb1c
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ContDiff Topology TensorProduct
open GlobalTheory GlobalTheory.EnvCommLie
open GlobalTheory.SmoothForms
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CentralOps
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D}
open Classical
theorem solution (R : RealPoints θ V) (x : GlobalTheory.AutFinLit.LieC V) :
    envRepAll R (UniversalEnvelopingAlgebra.ι ℂ x) ∈ Algebra.adjoin ℂ (Set.range (opInf R)) := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]; exact zero_mem _
  | of τ y =>
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]; exact zero_mem _
    | tmul c X => rw [envRepAll_ι_of_tmul]; exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self _)) c
    | add a b ha hb => rw [map_add, map_add, map_add]; exact add_mem ha hb
  | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
