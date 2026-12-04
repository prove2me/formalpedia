-- Prove2me | solution 1 for GlobalTheory.HeisLaw.aCo_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:19:34.448968+00:00
-- url     : https://prove2.me/submissions/3fff3cb7-9910-4bd2-8986-b0a8075ea4b1

import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_6c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NEqAndIsClosed
import Definitions.hex_51.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaUnipotentActionCocycle
import Theorems.hex_1f.hex_94.Thm_GlobalTheory_HeisLaw_lower_iA
import Theorems.hex_db.hex_b2.Thm_GlobalTheory_HeisLaw_sum_mem_span
import Theorems.hex_dd.hex_38.Thm_GlobalTheory_HeisLaw_act_fTop
import Theorems.hex_f0.hex_92.Thm_GlobalTheory_HeisLaw_span_pred
import Theorems.hex_dd.hex_32.Thm_GlobalTheory_BesselClosed_spanLt_mono
import Theorems.hex_2e.hex_97.Thm_GlobalTheory_Per_FJDat_coords_of
import Theorems.hex_44.hex_4d.Thm_GlobalTheory_RootExch_iA_add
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
theorem _root_.solution {n n' : GA D B} (hn : n ∈ d.N) (hn' : n' ∈ d.N) : d.aCo (n * n') = d.aCo n + d.aCo n' := by
  obtain ⟨b, h⟩ := act_fTop d hn
  obtain ⟨b', h'⟩ := act_fTop d hn'
  obtain ⟨c, -, hc⟩ := add_mem (add_mem (sum_mem_span d b) (lower_iA d hn (d.aCo n')))
    (add_mem (spanLt_mono (Nat.sub_le _ _) (span_pred d hn (sum_mem_span d b'))) (sum_mem_span d b'))
  refine (d.coords_of _ _ c ?_).1
  change _ = _ + iA ι _ + _
  unfold actV at h h' ⊢
  rw [mulVec_mul, h', Matrix.mulVec_add, Matrix.mulVec_add, h, ← hc, iA_add]
  abel
end GlobalTheory.HeisLaw
