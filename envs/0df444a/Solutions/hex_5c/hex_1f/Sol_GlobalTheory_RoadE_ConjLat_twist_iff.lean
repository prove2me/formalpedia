-- Prove2me | solution 1 for GlobalTheory.RoadE.ConjLat.twist_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:37:39.045716+00:00
-- url     : https://prove2.me/submissions/f73a035a-4b82-4e5d-9493-d310bb5f03aa

import Mathlib
import Definitions.hex_db.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemPass
import Definitions.hex_8e.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTrSelf
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_0e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeDecompositionOfIdeleApprox
import Definitions.hex_af.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistLattice
import Theorems.hex_8a.hex_4e.Thm_GlobalTheory_RoadE_ConjLat_vm_vm
import Theorems.hex_1d.hex_12.Thm_GlobalTheory_RoadE_ConjLat_vm_mem
import Theorems.hex_5e.hex_89.Thm_GlobalTheory_RoadE_ConjLat_mem_twist
import Theorems.hex_a8.hex_fc.Thm_GlobalTheory_RoadE_ConjLat_vm_add_smul
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_e7.hex_44.Thm_GlobalTheory_AllClasses_IsIsometryTower_twist
import Theorems.hex_a6.hex_f6.Thm_GlobalTheory_AllClasses_Occurs_twist
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_20.hex_58.Thm_GlobalTheory_BiextTriv_IsNormGen_twist
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_DeRham_IsLieImage_sub_mem
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_dd.hex_8f.Thm_GlobalTheory_EvenTriv_Compat_twist
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_ea.hex_5f.Thm_GlobalTheory_LinDescent_mem_twist
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_2c.hex_ac.Thm_GlobalTheory_VB_IsVB_twist
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.HilbFam GlobalTheory.WpFam GlobalTheory.QFam ReciprocityTheory.ChartRestriction.L1
open scoped UpperHalfPlane nonZeroDivisors Matrix
set_option autoImplicit false
open GlobalTheory GlobalTheory.RoadE GlobalTheory.RoadE.ConjLat
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.RoadE.ConjLat
theorem _root_.solution {N d : ℕ} {L : Lat F} (hL : HasLevel N L) {α : Matrix (Fin 2) (Fin 2) (ZMod N)}
    {W V Z Z' Z'' : Matrix (Fin 2) (Fin 2) ℤ} (h1 : α.map (ZMod.cast : ZMod N → ℤ) * W = 1 + (N : ℤ) • Z)
    (h2 : W * α.map (ZMod.cast : ZMod N → ℤ) = 1 + (N : ℤ) • Z') (h3 : W * V = 1 + (d : ℤ) • Z'')
    {x : Fin 2 → F} (hx : (d : 𝓞 F) • x ∈ stdLat F) : x ∈ HilbFam.twist N L α ↔ vm x W ∈ L := by
  rw [mem_twist]
  constructor
  · rintro ⟨l, hl, z, hz, rfl⟩
    rw [vm_add_smul, vm_vm l h1]
    exact add_mem (add_mem hl (hL.1 _ (vm_mem (hL.2 hl) _))) (hL.1 _ (vm_mem hz _))
  · intro h
    have hs : x ∈ stdLat F := by
      have e := vm_vm x h3
      have e' := vm_add_smul 0 x (d : 𝓞 F) Z''
      have e0 : vm (0 : Fin 2 → F) Z'' = 0 := Matrix.zero_vecMul _
      rw [zero_add, e0, zero_add] at e'
      rw [← e'] at e
      rw [eq_sub_of_add_eq e.symm]
      exact sub_mem (vm_mem (hL.2 h) _) (vm_mem hx _)
    exact ⟨_, h, -vm x Z', neg_mem (vm_mem hs _), by rw [vm_vm x h2, smul_neg, add_neg_cancel_right]⟩
end GlobalTheory.RoadE.ConjLat
