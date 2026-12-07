-- Prove2me | solution 2 for PIW.FdPA.lminor_last
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:59:49.289482+00:00
-- url     : https://prove2.me/submissions/9ef84014-b5af-4238-bc06-29a70550af6b

import Definitions.hex_13.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_PointAssembly_ZnNonneg
import Definitions.hex_f4.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_PointAssembly_Frames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PIW PIW.FdPA
open ReciprocityTheory.ChartRestriction.G.FD NumberField Complex Metric
open scoped ComplexConjugate
noncomputable section
theorem solution {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) : lminor M (Fin.last r) = M.det := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
