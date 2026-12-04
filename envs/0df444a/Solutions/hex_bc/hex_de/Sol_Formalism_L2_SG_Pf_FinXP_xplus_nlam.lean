-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FinXP.xplus_nlam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:08:54.372915+00:00
-- url     : https://prove2.me/submissions/f529b306-86f8-4a5d-94d0-6b4a5f6df892

import Mathlib
import Definitions.hex_5b.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TermTieOf
import Definitions.hex_52.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NeatTies
import Definitions.hex_e8.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LatSpanLeSpan
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_d0.hex_fe.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AutLzFinite
import Definitions.hex_bf.hex_d8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_DifferentIdealMapNeBot
import Definitions.hex_35.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_XLeSpanEXLam
import Theorems.hex_68.hex_a2.Thm_Formalism_L2_SG_Pf_isotropicSpan_orthogonal_anisotropicVector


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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.Full
set_option linter.unusedVariables false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FinXP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace Formalism.L2.SG.Pf.FinXP
theorem _root_.solution {Λ : Submodule (𝓞 E) S.V} {G : LFlag S r T'} {n : S.V ≃ₗ[E] S.V} (hn : n ∈ NLam Λ G)
    {w : S.V} (hw : w ∈ Xplus G) : n w ∈ Xplus G := by
  unfold Xplus FlagG.Xplus at hw ⊢
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have hz := hn.2.2 _ (isotropicSpan_orthogonal_anisotropicVector G)
  have hxX : n x ∈ Xsp G := nlam_presX hn x hx
  refine Submodule.mem_sup.2 ⟨n x + c • (n G.fl.z - G.fl.z), add_mem hxX (Submodule.smul_mem _ c hz), c • G.fl.z,
    Submodule.mem_span_singleton.2 ⟨c, rfl⟩, ?_⟩
  rw [map_add, map_smul]
  module
end Formalism.L2.SG.Pf.FinXP
