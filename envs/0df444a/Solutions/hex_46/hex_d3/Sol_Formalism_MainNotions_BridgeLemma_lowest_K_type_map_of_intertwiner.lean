-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.lowest_K_type_map_of_intertwiner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:10:53.834741+00:00
-- url     : https://prove2.me/submissions/a5f85169-7c7b-4f17-8746-4fd304ecbb4d

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_af.hex_b2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_TraceConjMulEqHilbertSchmidt
import Theorems.hex_6d.hex_b8.Thm_Formalism_MainNotions_BridgeLemma_K_type_map_of_intertwiner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexOrder
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (ε : Fin n → Bool) (lam : Fin n → ℝ) (σ₁ σ₂ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H))
    (U V : H →L[ℂ] H) (hUV : ∀ v, U (V v) = v) (hVU : ∀ v, V (U v) = v)
    (hint : ∀ g ∈ Formalism.REAL.Kset ε, ∀ v, σ₁ g (U v) = U (σ₂ g v)) (w : H) (hw : w ∈ lowKSub ε lam σ₂) :
    U w ∈ lowKSub ε lam σ₁ := by
  have hle : lowKSub ε lam σ₂ ≤ (lowKSub ε lam σ₁).comap (U : H →ₗ[ℂ] H) := by
    unfold lowKSub
    refine sSup_le fun S hS => ?_
    intro x hx
    rw [Submodule.mem_comap]
    exact (le_sSup (show S.map (U : H →ₗ[ℂ] H) ∈ {S | IsKTypeOf ε σ₁ (Formalism.QuantumDeterminants.lowK ε lam) S} from
      K_type_map_of_intertwiner ε σ₁ σ₂ U V hUV hVU hint (Formalism.QuantumDeterminants.lowK ε lam) S hS) :
        S.map (U : H →ₗ[ℂ] H) ≤ lowKSub ε lam σ₁) (Submodule.mem_map_of_mem hx)
  exact hle hw
end Formalism.MainNotions.BridgeLemma
