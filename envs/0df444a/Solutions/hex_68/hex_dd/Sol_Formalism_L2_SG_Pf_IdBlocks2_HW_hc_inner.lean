-- Prove2me | solution 1 for Formalism.L2.SG.Pf.IdBlocks2.HW.hc_inner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:47:22.783858+00:00
-- url     : https://prove2.me/submissions/92cb650f-936c-4d13-940f-1b139cfe80d1

import Definitions.hex_f1.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdBlocks
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c0.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingNumericalData
import Definitions.hex_58.hex_0e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DistinctWordsDistinctParameters
import Theorems.hex_95.hex_8f.Thm_Formalism_L2_SG_Pf_IdBlocks2_HW_kset_uj
import Theorems.hex_ac.hex_3b.Thm_PI_UnitaryGroupMassFormula_PhConvProj_SelfAdj_inner_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Matrix
open scoped InnerProductSpace ComplexConjugate
open Matrix Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.IdBlocks2 Formalism.L2.SG.Pf.IdBlocks2.HW
variable {k : ℕ} {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℂ V']
namespace Formalism.L2.SG.Pf.IdBlocks2.HW
theorem _root_.solution {u : Fin k → ℝ} {σ : Matrix (Fin k) (Fin k) ℂ → (V →L[ℂ] V)} (hσ : IsHCTypeU k u σ)
    {g : Matrix (Fin k) (Fin k) ℂ} (hg : g ∈ Formalism.REAL.Kset (allPos k)) (p q : V) :
    ⟪σ g p, σ g q⟫_ℂ = ⟪p, q⟫_ℂ := by
  have hn := hσ.2.2.1.2.1
  let f : V →ₗᵢ[ℂ] V := ⟨(σ g : V →ₗ[ℂ] V), fun x => hn g (kset_uj hg) x⟩
  exact f.inner_map_map p q
end Formalism.L2.SG.Pf.IdBlocks2.HW
