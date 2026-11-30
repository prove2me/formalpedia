-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.coord_ff_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:44:15.012363+00:00
-- url     : https://prove2.me/submissions/45d059ce-a18f-4eec-9dde-6721ab35d25e

import Definitions.hex_71.hex_d7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_ProdModeCharExp
import Definitions.hex_4f.hex_b9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TsubValInjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution (k : Matrix (Fin n) (Fin n) ℂ) (s s' : Finset (Fin (n * n))) :
    (fockBasis n).coord s (ff ε k (fockBasis n s')) = ffMat ε k s s' := by
  rw [ffMat, LinearMap.toMatrix_apply, Module.Basis.coord_apply, AlgHom.toLinearMap_apply]
end ReciprocityTheory.ChartRestriction.DS.TRGap
