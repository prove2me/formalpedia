-- Prove2me | solution 2 for P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaS_ab__of_5e0591d2c43e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:43:20.73787+00:00
-- url     : https://prove2.me/submissions/0f19152c-e117-4b12-9d06-6d845c7833cd

import Mathlib
import Definitions.hex_04.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaK
import Definitions.hex_65.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmLocPf
import Definitions.hex_d7.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarGlob
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_f5.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaS
import Theorems.hex_c6.hex_8b.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaS_indep2
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_68.hex_15.Thm_Formalism_L2_Col_CoordAt_sub_mem
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key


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
open NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdBetaS
open OmP
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdBetaS
theorem _root_.solution {TA T' : E} (A : FlagG S r TA) (B₁ B₂ : FlagG S r T') (β : S.V ≃ₗ[E] S.V)
    {x₁' x₂'' Ω'₁ Ω'₂ : S.V} {a' b' σ : E} (hβx : β x₁' ∈ B₂.X) (hx₂ : x₂'' ∈ B₂.X) (hβz : β B₁.z = B₂.z)
    (hω : Ω'₂ - σ • A.z ∈ A.X) (hβΩ : β Ω'₁ - Ω'₂ ∈ B₂.X)
    (h2 : (x₂'' + b' • (B₂.z + T' • Ω'₂)) - β (x₁' + a' • (B₁.z + T' • Ω'₁)) ∈ B₂.X)
    (hli : LinearIndependent E (Sum.elim B₂.fvec A.fvec)) : a' = b' := by
  have e : β (x₁' + a' • (B₁.z + T' • Ω'₁)) = β x₁' + a' • (B₂.z + T' • β Ω'₁) := by
    rw [map_add, map_smul, map_add, map_smul, hβz]
  rw [e] at h2
  have key : (b' - a') • B₂.z + ((b' - a') * T' * σ) • A.z =
      ((x₂'' + b' • (B₂.z + T' • Ω'₂)) - (β x₁' + a' • (B₂.z + T' • β Ω'₁)) - (x₂'' - β x₁') +
        (a' * T') • (β Ω'₁ - Ω'₂)) - ((b' - a') * T') • (Ω'₂ - σ • A.z) := by
    module
  have hmem : (b' - a') • B₂.z + ((b' - a') * T' * σ) • A.z ∈ B₂.X ⊔ A.X := by
    rw [key]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.add_mem _ (Submodule.sub_mem _ h2
      (Submodule.sub_mem _ hx₂ hβx)) (Submodule.smul_mem _ _ hβΩ)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ hω))
  exact (sub_eq_zero.1 (indep2 B₂ A hli hmem).1).symm
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdBetaS
