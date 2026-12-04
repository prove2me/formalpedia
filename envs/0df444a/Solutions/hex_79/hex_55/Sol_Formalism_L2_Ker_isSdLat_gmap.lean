-- Prove2me | solution 1 for Formalism.L2.Ker.isSdLat_gmap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:09:09.53771+00:00
-- url     : https://prove2.me/submissions/61b2df16-19c6-46e4-9366-7d5f9ff2b7b1

import Mathlib
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_1f.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivGen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.Ker
theorem _root_.solution {n : ℕ} {N : Submodule (𝓞 E) (Sp E n)} (hN : IsSdLat N) (γ : UF E n) : IsSdLat (gmap γ.1 N) := by
  refine ⟨gmap_lattice γ.1 N hN.1, ?_⟩
  change dual (hStd E n) (gmap γ.1 N) = gmap γ.1 N
  rw [dual_gmap γ.1 γ.2, hN.2]
end Formalism.L2.Ker
