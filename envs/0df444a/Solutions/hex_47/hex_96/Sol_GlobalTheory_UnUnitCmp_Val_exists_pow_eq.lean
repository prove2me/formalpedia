-- Prove2me | solution 1 for GlobalTheory.UnUnitCmp.Val.exists_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:12:52.263712+00:00
-- url     : https://prove2.me/submissions/f9d2055a-92be-4bc6-878d-404197e1f47d

import Mathlib
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_bf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousCharacterFiniteOrderIntegralUnits
import Definitions.hex_49.hex_65.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InfDiagMulFinPartI
import Theorems.hex_9f.hex_4d.Thm_GlobalTheory_UnUnitCmp_Val_infDiag_mul_finPartI
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_59.hex_6c.Thm_GlobalTheory_Mem_UnitIndex_finiteIndex_unitIdl_sup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnUnitCmp GlobalTheory.UnUnitCmp.Val
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.UnUnitCmp.Val
theorem _root_.solution (x : Ideles L) (hx : IsFinIdele x) :
    ∃ h : ℕ, 0 < h ∧ ∃ (u : Ideles L) (k : Lˣ), IsFinIdele u ∧ u ∈ unitIdl L ∧ x ^ h * infDiag k = u * diagUnits L k := by
  have := GlobalTheory.Mem.UnitIndex.finiteIndex_unitIdl_sup L
  refine ⟨_, Nat.pos_of_ne_zero this.index_ne_zero, ?_⟩
  obtain ⟨u, hu, _, ⟨k, rfl⟩, e⟩ := Subgroup.mem_sup.1 ((unitIdl L ⊔ (diagUnits L).range).pow_index_mem x)
  have hf : finPartI L x = x := Units.ext (Prod.ext (funext hx).symm rfl)
  refine ⟨finPartI L u, k, fun _ => rfl, hu, ?_⟩
  rw [← hf, ← map_pow, ← e, map_mul, mul_assoc, mul_comm _ (infDiag k), infDiag_mul_finPartI]
end GlobalTheory.UnUnitCmp.Val
