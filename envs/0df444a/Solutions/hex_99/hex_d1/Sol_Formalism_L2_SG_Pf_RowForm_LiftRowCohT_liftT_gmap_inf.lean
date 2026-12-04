-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.LiftRowCohT.liftT_gmap_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:23:43.148487+00:00
-- url     : https://prove2.me/submissions/4f74dc22-e84f-4706-a0a4-c0853a1619b0

import Mathlib
import Definitions.hex_33.hex_35.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_LiftRowCoh
import Definitions.hex_0c.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelativeEquivalence_DCRelEquivAllHolds
import Definitions.hex_02.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_LiftRowCohT
import Theorems.hex_61.hex_a0.Thm_Formalism_L2_SG_Pf_RowForm_LiftRowCohT_liftT_mem_gmap
import Theorems.hex_0b.hex_db.Thm_Formalism_L2_SG_Pf_RowForm_LiftRowCohT_liftT_maps
import Theorems.hex_e8.hex_78.Thm_P2M_PI_DCRelEquiv_UnitaryGroupMassFormula_gmap_inv__61df5d0413f7
import Theorems.hex_df.hex_59.Thm_P2M_PI_DCRelEquiv_UnitaryGroupMassFormula_gmap_mul__68e6ad09550b
import Theorems.hex_04.hex_7c.Thm_P2M_PI_DCRelEquiv_UnitaryGroupMassFormula_gmap_one__53f5c1665cca
import Theorems.hex_a2.hex_b9.Thm_P2M_PI_UnitaryGroupMassFormula_BetaModX_gmap_mul__e9fd65a91f33
import Theorems.hex_b3.hex_9e.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_isom_app
import Theorems.hex_1d.hex_24.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_mem_orth_iff
import Theorems.hex_cd.hex_bf.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_nlam_inv
import Theorems.hex_9c.hex_4f.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_nlam_maps_X
import Theorems.hex_ec.hex_cf.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_nlam_mul
import Theorems.hex_a9.hex_98.Thm_PI_SRW_mem_orth_iff
import Theorems.hex_03.hex_b7.Thm_PI_TCS_TrE_toO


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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
open PI.DCRelEquiv.UnitaryGroupMassFormula (nlam_maps_X nlam_inv nlam_mul mem_orth_iff isom_app gmap_mul' gmap_inv' gmap_one')
open Formalism.L2.SG.Pf.RowForm.LiftRowCohT
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {Λ : Submodule (𝓞 E) S.V}
namespace Formalism.L2.SG.Pf.RowForm.LiftRowCohT
theorem _root_.solution {n : S.V ≃ₗ[E] S.V} (hn : Formalism.HermitianLatticesTheory.gmap n Λ = Λ) (U : Submodule E S.V) :
    Formalism.HermitianLatticesTheory.gmap n (Λ ⊓ toO S U) = Λ ⊓ toO S (U.map (n : S.V →ₗ[E] S.V)) := by
  ext v
  constructor
  · rintro ⟨w, ⟨hwΛ, hwU⟩, rfl⟩
    exact ⟨liftT_maps hn hwΛ, ⟨w, hwU, rfl⟩⟩
  · rintro ⟨hvΛ, ⟨w, hwU, rfl⟩⟩
    have hw : w ∈ Λ := by
      rw [← hn] at hvΛ
      exact liftT_mem_gmap.1 hvΛ
    exact ⟨w, ⟨hw, hwU⟩, rfl⟩
end Formalism.L2.SG.Pf.RowForm.LiftRowCohT
