-- Prove2me | solution 1 for GlobalTheory.HeisLaw.simple_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:50:43.571311+00:00
-- url     : https://prove2.me/submissions/cfa498ae-6f85-43e0-bbd7-3e42697de0a2

import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_6c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NEqAndIsClosed
import Definitions.hex_51.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaUnipotentActionCocycle
import Theorems.hex_53.hex_68.Thm_GlobalTheory_HeisLaw_mem_NS
import Theorems.hex_77.hex_6c.Thm_GlobalTheory_HeisLaw_lower
import Theorems.hex_ac.hex_15.Thm_Formalism_MainNotions_WeightAlgebra_ScalB_lower
import Theorems.hex_95.hex_fd.Thm_GlobalTheory_BesselClosed_mem_NS_iff
import Theorems.hex_be.hex_56.Thm_GlobalTheory_BesselClosed_mem_spanLt_iff
import Theorems.hex_4b.hex_35.Thm_GlobalTheory_BesselCompare_hA_vec
import Theorems.hex_17.hex_da.Thm_GlobalTheory_RootExch_hA_sub
import Theorems.hex_be.hex_19.Thm_GlobalTheory_RootExch_mulVec_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Per MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData (hA vecA actV)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeisLaw
open GlobalTheory.BesselCompare GlobalTheory.RootExch GlobalTheory.BesselClosed
variable {D : D7} {L A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
variable (d : FJDat L A B ι)
namespace GlobalTheory.HeisLaw
theorem _root_.solution {n n' : GA D B} (hn : n ∈ d.N) (hn' : n' ∈ d.N) (i j : Fin d.ρ) (hij : j.1 = i.1 + 1) :
    hA B (actV B (n * n') (d.e j)) (vecA B (d.f i)) =
      hA B (actV B n (d.e j)) (vecA B (d.f i)) + hA B (actV B n' (d.e j)) (vecA B (d.f i)) := by
  have h1 := (mem_NS_iff.1 (mem_NS d hn')).1 j
  rw [hij] at h1
  have h2 := ((mem_spanLt_iff d.ef).1 (lower d hn h1)).1 i le_rfl
  rw [hA_sub, hA_sub, hA_vec, d.ef, if_neg (fun e => by subst e; omega), map_zero, Matrix.mulVec_sub, hA_sub] at h2
  unfold actV at h2 ⊢
  rw [mulVec_mul]
  linear_combination h2
end GlobalTheory.HeisLaw
