-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_mem_idealOver_578626039108
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:20:15.557933+00:00
-- url     : https://prove2.me/submissions/57c228c2-ed58-4190-8f51-81531a886c51

import Mathlib
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Theorems.hex_cf.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_mConeMap_eq_of_isMultiHomog_e20c57d5fac0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω) (S : Type) [CommRing S]
variable {y S}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
theorem _root_.solution {f : MRing ι} {d : K → ℕ} (hf : IsMultiHomog f d) (h0 : aeval y f = 0) :
    MvPolynomial.map (Int.castRingHom S) f ∈ idealOver y S := by
  apply Ideal.mem_map_of_mem
  show mConeMap y f = 0
  rw [ProjLine.mConeMap_eq_of_isMultiHomog y hf, h0, map_zero, zero_mul]
end GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
