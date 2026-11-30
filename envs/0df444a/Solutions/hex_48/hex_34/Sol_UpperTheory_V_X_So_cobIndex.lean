-- Prove2me | solution 1 for UpperTheory.V.X.So.cobIndex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:56:35.142129+00:00
-- url     : https://prove2.me/submissions/74956dbf-378a-42da-afe4-6c98a8bc26cf

import Definitions.hex_7d.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoDefs
import Definitions.hex_c1.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoCobIndex
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom



set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.X
namespace UpperTheory.V.X.So
theorem _root_.solution :
    ∀ (O Γ : Type) [CommRing O] [IsDomain O] [CharZero O] [Group Γ] (θ : Γ →* Oˣ) (z : Γ → O), Coc θ z → ∀ U D : Subgroup Γ, U.relIndex D ≠ 0 → CobOn θ z (U ⊓ D) → CobOn θ z D := by
  intro O Γ _ _ _ _ θ z hz U D hUD hcob
  obtain ⟨a, ha, m, hm⟩ := hcob
  haveI : (U.subgroupOf D).FiniteIndex := ⟨hUD⟩
  haveI : Fintype (D ⧸ U.subgroupOf D) := Fintype.ofFinite _
  let T : D ⧸ U.subgroupOf D → O := fun q => a * z ((q.out : D) : Γ) - (θ ((q.out : D) : Γ) : O) * m
  have key : ∀ (g : D) (q : D ⧸ U.subgroupOf D), T (g • q) = a * z (g : Γ) + (θ (g : Γ) : O) * T q := by
    intro g q
    have e1 : g • q = (QuotientGroup.mk (g * q.out) : D ⧸ U.subgroupOf D) := by
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      rfl
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (U.subgroupOf D) (g * q.out)
    have hhU : ((h : D) : Γ) ∈ U ⊓ D := ⟨Subgroup.mem_subgroupOf.1 h.2, (h : D).2⟩
    have hmh := hm _ hhU
    simp only [T]
    rw [e1, hh]
    simp only [Subgroup.coe_mul, map_mul, Units.val_mul]
    rw [hz, hz]
    simp only [map_mul, Units.val_mul]
    linear_combination (θ (g : Γ) : O) * (θ ((q.out : D) : Γ) : O) * hmh
  have hn : (Fintype.card (D ⧸ U.subgroupOf D) : O) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    exact Fintype.card_ne_zero
  refine ⟨(Fintype.card (D ⧸ U.subgroupOf D) : O) * a, mul_ne_zero hn ha, -(∑ q, T q), ?_⟩
  intro g hg
  have hs : ∑ q, T ((MulAction.toPerm (⟨g, hg⟩ : D)) q) = ∑ q, T q := Equiv.sum_comp _ T
  simp only [MulAction.toPerm_apply, key, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hs
  linear_combination hs
end UpperTheory.V.X.So
