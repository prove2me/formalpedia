-- Prove2me | solution 3 for DiscreteGroups.sglob.DzRed.val_invT
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:34:17.439988+00:00
-- url     : https://prove2.me/submissions/a1f69fda-f885-44e0-bd18-62fad9c58db1

import Mathlib
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_cf.hex_19.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedTil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzRed
variable {R : Type} [CommRing R]
theorem solution (a : ℕ) (g : GL (Fin a) R) :
    ((GlobalTheory.CuspRep.invT a R g : GL (Fin a) R) : Matrix (Fin a) (Fin a) R) = ((g⁻¹ : GL (Fin a) R) : Matrix _ _ R)ᵀ := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
