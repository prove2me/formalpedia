-- Prove2me | solution 1 for RMT.MatrixBilinearNet.codomainNet_nonempty_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:53:58.002366+00:00
-- url     : https://prove2.me/submissions/0c544356-eab8-41e5-8beb-f5e74b539da5

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_67.hex_e4.Thm_RMT_euclideanUnitSphere_nonempty_of_pos
import Theorems.hex_ea.hex_bc.Thm_RMT_MatrixBilinearNet_exists_codomain_near

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
namespace MatrixBilinearNet
theorem _root_.solution {m n : ℕ} {ε : ℝ}
    (N : MatrixBilinearNet m n ε) (hm : 0 < m) :
    N.codomainNet.Nonempty := by
  obtain ⟨y, hy⟩ := euclideanUnitSphere_nonempty_of_pos (n := m) hm
  obtain ⟨y₀, hy₀, _⟩ := N.exists_codomain_near hy
  exact ⟨y₀, hy₀⟩
end MatrixBilinearNet
end RMT
