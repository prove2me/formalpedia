-- Prove2me | solution 1 for LateralTheory.E.H2CurveOrder.LeafUnitRootPf.LeafUnitRoot_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:00:15.793989+00:00
-- url     : https://prove2.me/submissions/f8103258-f528-4111-9b88-c3a46b5539d6

import Definitions.hex_97.hex_f4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumSecSurjPf
import Definitions.hex_32.hex_8b.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafUnitRootPf
import Theorems.hex_f0.hex_3b.Thm_P2M_LateralTheory_E_H2CurveOrder_LeafUnitRootPf_k__etale_surj_234a2729c6d6
import Theorems.hex_c2.hex_02.Thm_P2M_LateralTheory_E_H2CurveOrder_LeafUnitRootPf_k__k__53385c9f3c08
import Theorems.hex_35.hex_20.Thm_LateralTheory_E_H2CurveOrder_LeafUnitRootPf_unitsToSec_nat
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_d4.hex_af.Thm_LateralTheory_E_H2CurveOrder_KummerH0Surjection_pow_unitsToSec
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open Polynomial
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumSeqPf LateralTheory.E.H2CurveOrder.KummerH0Surjection
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafUnitRootPf
variable {R : Type} [CommRing R]
namespace LateralTheory.E.H2CurveOrder.LeafUnitRootPf
theorem _root_.solution : LateralTheory.E.H2CurveOrder.LeafKumSecSurjPf.LeafUnitRoot := by
  intro q _ V hq b
  obtain ⟨he, hs⟩ := kπ_etale_surj q V b hq
  refine Scheme.etaleTopology.superset_covering ?_ (Precoverage.generate_mem_toGrothendieck
    ((Scheme.singleton_mem_precoverage_iff (P := @Etale) (kπ q V b)).2 ⟨hs.surj, he⟩))
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨⟩
  have hroot : (AdjoinRoot.root (kf q b)) ^ q = algebraMap _ (AdjoinRoot (kf q b)) (b : Γ(V, ⊤)) := by
    have h2 : AdjoinRoot.mk (kf q b) (X ^ q - C (b : Γ(V, ⊤))) = 0 := AdjoinRoot.mk_self
    rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h2
    exact sub_eq_zero.1 h2
  have hu : IsUnit (AdjoinRoot.root (kf q b)) :=
    (isUnit_pow_iff (NeZero.ne q)).1 (hroot ▸ b.isUnit.map _)
  refine ⟨unitsToSec _ (Additive.ofMul (Units.map (kψ q V b).hom hu.unit)), ?_⟩
  have e := pow_unitsToSec q (kW q V b) (Additive.ofMul (Units.map (kψ q V b).hom hu.unit))
  refine e.trans ?_
  rw [unitsToSec_nat]
  congr 1
  apply Additive.toMul.injective
  ext
  simp only [toMul_nsmul, toMul_ofMul, Units.val_pow_eq_pow_val, Units.coe_map, MonoidHom.coe_coe,
    IsUnit.unit_spec]
  rw [← map_pow, hroot, ← kφ_kψ]
  rfl
end LateralTheory.E.H2CurveOrder.LeafUnitRootPf
