-- Prove2me | solution 1 for GlobalTheory.Adelic.LinSys.mem_subPts_cut_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:50:56.948283+00:00
-- url     : https://prove2.me/submissions/05523e48-3f11-4516-a750-cad9fa181646

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_42.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsResMEqSecHomSecToPow
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_0e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSubPtsCutBaseChangeIff
import Theorems.hex_82.hex_94.Thm_GlobalTheory_Adelic_mem_support_cutIdeal
import Theorems.hex_0b.hex_73.Thm_GlobalTheory_Adelic_LinSys_baseHom_ptOver
import Theorems.hex_ab.hex_e5.Thm_GlobalTheory_Adelic_LinSys_val_ne_zero_iff
import Theorems.hex_21.hex_d9.Thm_GlobalTheory_Adelic_LinSys_val_comb
import Theorems.hex_f9.hex_09.Thm_GlobalTheory_Adelic_LinSys_mem_subPts_iff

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
open GlobalTheory GlobalTheory.Adelic
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.Points GlobalTheory.Twist
open GlobalTheory.ThickeningDetermines (secIdeal)
open GlobalTheory.Adelic.LinSys
variable {k : Type} [Field k] (S : LinSys k)
namespace GlobalTheory.Adelic.LinSys
theorem _root_.solution {ι : Type} (s : ι → Fin S.N → k) {Ω : Type} [Field Ω] [Algebra k Ω] (x : S.Pt Ω) :
    x ∈ S.subPts (S.cut s) Ω ↔ ∀ i, ∑ j, algebraMap k Ω (s i j) * S.coords x.1 j = 0 := by
  rw [mem_subPts_iff, cut, mem_support_cutIdeal]
  refine forall_congr' fun i => ?_
  rw [← val_ne_zero_iff, not_not, val_comb, baseHom_ptOver]
end GlobalTheory.Adelic.LinSys
