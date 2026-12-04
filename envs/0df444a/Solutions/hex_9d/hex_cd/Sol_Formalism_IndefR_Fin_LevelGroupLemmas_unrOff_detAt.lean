-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.unrOff_detAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:19:44.217497+00:00
-- url     : https://prove2.me/submissions/127427a5-a72e-485d-9e4b-88667e15b26b

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_fe.hex_1a.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TameAtOne
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_52.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemUniq
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Mathlib.NumberTheory.NumberField.ClassNumber
import Definitions.hex_2b.hex_d9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartDetAtInvInt
import Theorems.hex_09.hex_f7.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_detAt_val
import Theorems.hex_09.hex_8d.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_finPart_det_int
import Theorems.hex_5e.hex_17.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_one_mem_intAE
import Theorems.hex_db.hex_f7.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_infPart_idemAt
import Theorems.hex_29.hex_77.Thm_Formalism_IndefR_Fin_intAE_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
set_option maxHeartbeats 1000000
namespace Formalism.IndefR.Fin.LevelGroupLemmas
theorem _root_.solution {e e₁ : AE D} {PP₁ : Formalism.L2.DIV.Pl D.host.E} (hPP₁ : Formalism.L2.NTheta.IsIdemAt e₁ PP₁)
    (horth : (e + cA D e) * e₁ = 0) (V : HSp D) {g : GA D V} {β : GL (Fin V.rank) (Lev.EAf D)}
    (hg : Lev.finE V g ∈ Formalism.L2.DIV.St β) {χ : (AE D)ˣ →* Circle} (hU : UnrOff e χ) : χ (detAt e₁ V g) = 1 := by
  have he₁ := hPP₁.1.1
  have hinf := infPart_idemAt hPP₁
  have hint := idemAt_int hPP₁
  have hginv : Lev.finE V g⁻¹ ∈ Formalism.L2.DIV.St β := by rw [map_inv]; exact inv_mem hg
  have hx : ((detAt e₁ V g : (AE D)ˣ) : AE D) = e₁ * (mt V g).det + (1 - e₁) := detAt_val he₁ V g
  have hxi : (((detAt e₁ V g)⁻¹ : (AE D)ˣ) : AE D) = e₁ * (mt V g⁻¹).det + (1 - e₁) := by
    apply Units.inv_eq_of_mul_eq_one_right
    have hd : (mt V g).det * (mt V g⁻¹).det = 1 := by rw [← Matrix.det_mul, mtG_inv, Matrix.det_one]
    rw [hx]
    linear_combination (e₁ * e₁) * hd + (2 - (mt V g).det - (mt V g⁻¹).det) * he₁
  refine hU _ ?_ ?_ ?_ ?_
  · rw [hx, map_add, map_mul, map_sub, map_one, hinf, zero_mul, zero_add, sub_zero]
  · rw [hx, map_add, map_mul, map_sub, map_one]
    exact add_mem (intAE_mul hint (finPart_det_int hg)) (sub_mem one_mem_intAE hint)
  · rw [hxi, map_add, map_mul, map_sub, map_one]
    exact add_mem (intAE_mul hint (finPart_det_int hginv)) (sub_mem one_mem_intAE hint)
  · rw [hx]
    linear_combination ((mt V g).det - 1) * horth
end Formalism.IndefR.Fin.LevelGroupLemmas
