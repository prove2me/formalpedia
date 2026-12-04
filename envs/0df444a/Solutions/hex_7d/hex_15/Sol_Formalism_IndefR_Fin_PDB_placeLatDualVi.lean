-- Prove2me | solution 1 for Formalism.IndefR.Fin.PDB.placeLatDualVi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:23:38.370379+00:00
-- url     : https://prove2.me/submissions/5c559fac-fde1-435e-a5a3-b1b1d1985871

import Definitions.hex_f4.hex_39.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualB
import Definitions.hex_5c.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ExistsNatIntFMat
import Theorems.hex_b9.hex_89.Thm_Formalism_IndefR_Fin_PDB_supp_fin
import Theorems.hex_8e.hex_0a.Thm_Formalism_IndefR_Fin_PDB_supp_inv
import Theorems.hex_5f.hex_a5.Thm_Formalism_IndefR_Fin_PDB_exists_nat_intF_mat
import Theorems.hex_41.hex_bf.Thm_Formalism_IndefR_Fin_PDB_actO_expand
import Theorems.hex_9b.hex_35.Thm_Formalism_IndefR_Fin_PDB_four_terms
import Theorems.hex_e0.hex_b4.Thm_Formalism_IndefR_Fin_PDB_lower
import Theorems.hex_26.hex_a9.Thm_Formalism_IndefR_Fin_PDB_upper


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
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.PDB
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Fin.PDB
theorem _root_.solution (D : D7) : PlaceLatDualVi D := by
  intro ψ _ S T ΛS ΛT hS hT e' he' g h hg hh
  obtain ⟨c, hc, hlow⟩ := lower hS hT
  obtain ⟨c', hc', hup⟩ := upper hS hT
  obtain ⟨kH, hkH, hH⟩ := exists_nat_intF_mat (supp_fin he' hh)
  obtain ⟨kG, hkG, hG⟩ := exists_nat_intF_mat (supp_fin he' (supp_inv hg))
  refine ⟨c * c' * kH * kG, Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hc hc') hkH) hkG, fun t ht => ?_⟩
  rw [actO_expand]
  exact four_terms hlow hH hG ht (hup t ht)
end Formalism.IndefR.Fin.PDB
