-- Prove2me | solution 1 for GlobalTheory.DegCnt.WnLat.pr_mem_Wn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:31:32.084468+00:00
-- url     : https://prove2.me/submissions/548713ae-d838-43fc-be4e-2bd6bd05e83d

import Mathlib
import Definitions.hex_07.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AtPBijective
import Definitions.hex_90.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummary
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnimodularTraceOnMiddleSpaceLift
import Theorems.hex_ff.hex_0b.Thm_GlobalTheory_DegCnt_NFGeom_II_le_uPerp
import Theorems.hex_50.hex_11.Thm_GlobalTheory_DegCnt_NFGeom_mem_perp_sup
import Theorems.hex_12.hex_57.Thm_GlobalTheory_DegCnt_NFGeom_proj_mem
import Theorems.hex_51.hex_46.Thm_GlobalTheory_DegCnt_NFGeom_sub_proj_perp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.DegVol
open scoped Pointwise ENNReal Classical
open GlobalTheory.DegVol.RefCov
noncomputable section
open Formalism.HermitianLatticeCounting.P
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.WnLat
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : HermSpace K V} {r : ℕ} (N : NF H r)
namespace GlobalTheory.DegCnt.WnLat
theorem _root_.solution {x : V} (hx : x ∈ uPerp N.F N.F') : pr N x ∈ N.Wn :=
  (NFGeom.mem_perp_sup _ _ _).2
    ⟨Submodule.sub_mem _ hx (NFGeom.II_le_uPerp N (NFGeom.proj_mem N x)), NFGeom.sub_proj_perp N x⟩
end GlobalTheory.DegCnt.WnLat
