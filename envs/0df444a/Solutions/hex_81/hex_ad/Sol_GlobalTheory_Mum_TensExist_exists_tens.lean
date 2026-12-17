-- Prove2me | solution 1 for GlobalTheory.Mum.TensExist.exists_tens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:28:32.081911+00:00
-- url     : https://prove2.me/submissions/677c2ccf-40d4-4b7e-9fb0-4a750afb7445

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_a5.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorPreDataRigidificationInvPsiZeroStatement
import Definitions.hex_6c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDataPsiIsEvenStatement
import Definitions.hex_5d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDataTauBimultiplicativeStatement
import Definitions.hex_95.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDataPsiMemMaximalIdealTendstoZeroStatement
import Definitions.hex_6c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorDegenerationDataOfUnimodularPosDef
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_dc.hex_c9.Thm_GlobalTheory_T_exists_tensorPreData_rigidification_inv_psi_zero
import Theorems.hex_60.hex_80.Thm_GlobalTheory_T_tensorData_psi_isEven
import Theorems.hex_3c.hex_00.Thm_GlobalTheory_T_tensorData_psi_mem_maximalIdeal_tendsto_zero
import Theorems.hex_14.hex_19.Thm_GlobalTheory_T_tensorData_tau_bimultiplicative
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.TensExist
namespace GlobalTheory.Mum.TensExist
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], AdmBase R (maximalIdeal R) → ∀ (D : DegData R (maximalIdeal R)) {r : ℕ} (W : Matrix (Fin r) (Fin r) ℤ), ((W + W.transpose).map (Int.cast : ℤ → ℝ)).PosDef → IsUnit (W + W.transpose).det → ∃ D' : DegData R (maximalIdeal R), Nonempty (Tens D.toPre D'.toPre W) := by
  intro R _ _ _ hA D r W hpos hdet
  obtain ⟨D', T, hrig⟩ := GlobalTheory.T.exists_tensorPreData_rigidification_inv_psi_zero R hA D W hpos hdet
  obtain ⟨hp, ht⟩ := GlobalTheory.T.tensorData_psi_mem_maximalIdeal_tendsto_zero R hA D D' W hpos T
  exact ⟨⟨D', GlobalTheory.T.tensorData_psi_isEven R hA D D' W T, GlobalTheory.T.tensorData_tau_bimultiplicative R hA D D' W T hrig, hp, ht⟩, ⟨T⟩⟩
end GlobalTheory.Mum.TensExist
