-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_projectionSide_mem_iff_ae4adda98c82
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:03:23.106743+00:00
-- url     : https://prove2.me/submissions/351ae40e-e804-4c9d-b5b9-1aa12b1a194e

import Definitions.hex_ec.hex_d6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowQ
import Definitions.hex_81.hex_c1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowR
import Theorems.hex_4e.hex_c7.Thm_P2M_Formalism_BasicNotions_Examples__NZ_projection_idem_8c7ed376f1e0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable (D : D7) (c : CentralCharacterOne D)
  (χ0 : Subalgebra.center ℂ (MonoidAlgebra ℂ (G0g D.nd)) →ₐ[ℂ] ℂ) (h0 : χ0 ⟨D.ntypes.e0, c.cen⟩ = 0)
  (hm : D.R.m ≠ 0) {n : ℕ} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE]
  [FiniteDimensional ℂ EE] (b : OrthonormalBasis (Fin n) ℂ EE) (a n1 : ℕ) (hn : n ≤ n1) (h1 : n1 ≤ a)
local notation "PS" => (projSide D c χ0 h0 hm b a n1 hn h1)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (μ) (x : En a) : x ∈ (PS).V0 μ ↔ eP a n1 x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact LinearMap.congr_fun (projection_idem a n1) y
  · intro h
    exact ⟨x, h⟩
end Formalism.BasicNotions.Examples₂.NZ
