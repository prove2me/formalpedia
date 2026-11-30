-- Prove2me | solution 1 for PI.InSClassConstW.map_Xflag_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:20:50.657902+00:00
-- url     : https://prove2.me/submissions/382693b8-1c2d-4659-a57d-f80b20ba3ea3

import Mathlib
import Definitions.hex_6f.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_FourParts
import Definitions.hex_2d.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagClassConstancy_FlagOfInSFRight
import Theorems.hex_e2.hex_31.Thm_PI_InSClassConstW_map_mem_Xflag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.InSClassConstW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.FourParts
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace PI.InSClassConstW
theorem _root_.solution {Λ : Submodule (𝓞 E) S.V} {T : E} {F : LFlag S r T} {n : S.V ≃ₗ[E] S.V}
    (hn : n ∈ NLam Λ F) (j : ℕ) : (Xflag F j).map (n : S.V →ₗ[E] S.V) = Xflag F j := by
  have hle : (Xflag F j).map (n : S.V →ₗ[E] S.V) ≤ Xflag F j := by
    rintro _ ⟨v, hv, rfl⟩
    exact map_mem_Xflag hn j hv
  haveI : FiniteDimensional E (Xflag F j) :=
    FiniteDimensional.span_of_finite E (Set.toFinite (F.fl.e '' {i : Fin r | i.1 < j}))
  exact Submodule.eq_of_le_of_finrank_eq hle (LinearEquiv.finrank_map_eq n _)
end PI.InSClassConstW
