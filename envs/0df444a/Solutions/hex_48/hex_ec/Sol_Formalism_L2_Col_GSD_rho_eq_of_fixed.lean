-- Prove2me | solution 1 for Formalism.L2.Col.GSD.rho_eq_of_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:16:37.682244+00:00
-- url     : https://prove2.me/submissions/5b9909da-7818-4627-8f95-87a7d4d2cd83

import Mathlib
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_c7.hex_1e.Def_Formalism_LocalToGlobal_Columns_RowFormsRank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : GSD K)
variable {S}
namespace Formalism.L2.Col
namespace GSD
theorem _root_.solution {d : S.D} {v : S.V} (hv : ∀ g : S.G, g • d = d → S.ρ g v = v) {g₁ g₂ : S.G}
    (e : g₁ • d = g₂ • d) : S.ρ g₁ v = S.ρ g₂ v := by
  have h1 : (g₂⁻¹ * g₁) • d = d := by rw [mul_smul, e, inv_smul_smul]
  have h2 : S.ρ g₁ = S.ρ g₂ * S.ρ (g₂⁻¹ * g₁) := by rw [← map_mul, mul_inv_cancel_left]
  rw [h2, Module.End.mul_apply, hv _ h1]
end GSD
end Formalism.L2.Col
