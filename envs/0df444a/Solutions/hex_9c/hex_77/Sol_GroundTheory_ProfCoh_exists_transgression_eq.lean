-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_transgression_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:58:13.768585+00:00
-- url     : https://prove2.me/submissions/50a6ea02-b16d-4398-91ca-d88168f9d5c4

import Mathlib
import Definitions.hex_81.hex_df.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Transgression
import Definitions.hex_4f.hex_85.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_FiveTerm
import Theorems.hex_d2.hex_0f.Thm_GroundTheory_ProfCoh_coe_cohomologyResInv_apply
import Theorems.hex_c4.hex_57.Thm_GroundTheory_ProfCoh_comp_vecCons_mk
import Theorems.hex_55.hex_22.Thm_GroundTheory_GroupCoh_coe_restrictionInv_apply
import Theorems.hex_19.hex_dc.Thm_GroundTheory_ProfCoh_cochainsComplex_d_one_apply
import Theorems.hex_9d.hex_91.Thm_GroundTheory_ProfCoh_cochainsComplex_d_one_eq_zero_iff
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_3a.hex_2e.Thm_GroundTheory_ProfCoh_cocycleOf_eq_iff
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_dd.hex_0d.Thm_GroundTheory_ProfCoh_iCycles_cocycleOf
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_fe.hex_92.Thm_GroundTheory_ProfCoh_tgCochain_d
import Theorems.hex_e5.hex_f4.Thm_GroundTheory_ProfCoh_transgression_eq_iff
import Theorems.hex_02.hex_4a.Thm_P2M_GroundTheory_ProfCoh_cohomologyConj___eq_iff_b9938274b86e
import Theorems.hex_8a.hex_d6.Thm_P2M_GroundTheory_ProfCoh_cohomology__cocycleOf_eq_49bed7e97aa3
import Theorems.hex_d7.hex_81.Thm_P2M_GroundTheory_ProfCoh_homology__succ_eq_zero_iff_e4b9472ff267
import Theorems.hex_29.hex_3d.Thm_P2M_GroundTheory_ProfCoh_homology__surjective_f0458ff33caf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.coe_restrictionInv_apply
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply


attribute [local simp] GroundTheory.ProfCoh.coe_cohomologyResInv_apply

set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]
variable [CompactSpace G] [TotallyDisconnectedSpace G] (hN : IsClosed (N : Set G))
namespace GroundTheory.ProfCoh
theorem _root_.solution (t : cohomology (A.quotientToInvariants N) 2)
    (ht : (cohomologyInfl A N 2).hom t = 0) : ∃ h, transgression A N hN h = t := by
  obtain ⟨ζ, rfl⟩ := homologyπ_surjective (cochainsComplex (A.quotientToInvariants N)) 2 t
  rw [cohomologyInfl, cohomologyMapAlong] at ht
  erw [homologyMap_homologyπ_apply] at ht
  obtain ⟨y₀, hy₀⟩ := (homologyπ_succ_eq_zero_iff _ 1 _).1 ht
  rw [iCycles_cyclesMap_apply] at hy₀
  set Zf : locallyConstantCochains (A.quotientToInvariants N) 2 :=
    ((cochainsComplex (A.quotientToInvariants N)).iCycles 2).hom ζ with hZf
  let ZA : G → G → A := fun g h =>
    ((Zf.1 ![(g : G ⧸ N), (h : G ⧸ N)] : Representation.invariants (A.ρ.comp N.subtype)) : A)
  let Y₀ : G → A := fun g => y₀.1 fun _ => g
  have hY₀ : ∀ g h, tgDiff A Y₀ g h = ZA g h := by
    intro g h
    have e := congrArg (fun v : locallyConstantCochains A 2 => v.1 ![g, h]) hy₀
    have hd := cochainsComplex_d_one_apply A y₀ ![g, h]
    refine hd.symm.trans (e.trans ?_)
    change (((Zf.1 (⇑(QuotientGroup.mk' N) ∘ ![g, h])) :
      Representation.invariants (A.ρ.comp N.subtype)) : A) = _
    rw [comp_vecCons_mk]
  set c : A := Y₀ 1 with hcdef
  have hc : c ∈ Representation.invariants (A.ρ.comp N.subtype) := by
    have := hY₀ 1 1
    simp only [tgDiff, one_mul, map_one, Module.End.one_apply, sub_self, zero_add] at this
    rw [hcdef, this]
    exact (Zf.1 _).2
  let Y : G → A := fun g => Y₀ g - c
  have hYdiff : ∀ g h, tgDiff A Y g h = ZA g h - A.ρ g c := by
    intro g h
    rw [← hY₀]
    simp only [tgDiff, Y, map_sub]
    abel
  have hZA : ∀ g g' h h' : G, (g : G ⧸ N) = g' → (h : G ⧸ N) = h' → ZA g h = ZA g' h' := by
    intro g g' h h' e1 e2
    simp only [ZA, e1, e2]
  have hρc : ∀ (g : G) (n : N), A.ρ (g * n) c = A.ρ g c := by
    intro g n
    rw [map_mul, Module.End.mul_apply]
    exact congrArg (A.ρ g) (hc n)
  have hY1 : Y 1 = 0 := sub_self _
  have hmk : ∀ n : N, ((n : G) : G ⧸ N) = ((1 : G) : G ⧸ N) := fun n => by
    rw [QuotientGroup.mk_one]
    exact (QuotientGroup.eq_one_iff _).2 n.2
  have hR : ∀ (g : G) (n : N), tgDiff A Y g n = 0 := by
    intro g n
    rw [hYdiff, hZA g g n 1 rfl (hmk n), ← hYdiff]
    simp [tgDiff, hY1]
  have hL : ∀ (n : N) (h : G), tgDiff A Y n h = 0 := by
    intro n h
    rw [hYdiff, hZA n 1 h h (hmk n) rfl, show A.ρ (n : G) c = A.ρ 1 c by
      rw [map_one]; exact hc n, ← hYdiff]
    simp [tgDiff, hY1]
  have hmr : ∀ (g : G) (n : N), Y (g * n) = Y g + A.ρ g (Y n) := by
    intro g n
    have := hR g n
    simp only [tgDiff] at this
    rw [← sub_eq_zero, ← neg_eq_zero, ← this]
    abel
  have hYc : IsLocallyConstant Y :=
    (y₀.2.comp_continuous (continuous_pi fun _ => continuous_id)).sub (IsLocallyConstant.const c)

  let zc : locallyConstantCochains (Rep.res N.subtype A) 1 :=
    ⟨fun g => Y (g 0 : G), hYc.comp_continuous (continuous_subtype_val.comp (continuous_apply 0))⟩
  have hzc : ((cochainsComplex (Rep.res N.subtype A)).d 1 (1 + 1)).hom zc = 0 :=
    (cochainsComplex_d_one_eq_zero_iff (Rep.res N.subtype A) zc).2 fun a b => hmr a b
  set z := cocycleOf 1 zc hzc with hzdef
  have hX : cocycleOneApply A N z = fun n : N => Y n := by
    funext n
    simp only [cocycleOneApply, hzdef, iCycles_cocycleOf]
    rfl
  have hlift : IsTgLift A N (cocycleOneApply A N z) Y := by
    rw [hX]
    refine ⟨hY1, hmr, fun h n => ?_⟩
    have h1 := hL n h
    have e : (n : G) * h = h * (GroundTheory.GroupCoh.conjHom N h n : G) := by
      simp only [GroundTheory.GroupCoh.coe_conjHom_apply]; group
    simp only [tgDiff] at h1
    rw [e, hmr] at h1
    rw [← sub_eq_zero, ← neg_eq_zero, ← h1]
    abel
  have hinv : (cohomologyπ _ 1).hom z ∈ cohomologyConjInvariants A N 1 := fun g =>
    (cohomologyConj_π_eq_iff A N z g).2 ⟨Y g, hlift.conj g⟩
  refine ⟨⟨_, hinv⟩, (transgression_eq_iff A N hN _ _).2 ⟨z, Y, hlift, hYc, rfl, ?_⟩⟩

  let w : locallyConstantCochains (A.quotientToInvariants N) 1 :=
    ⟨fun _ => ⟨-c, (Representation.invariants (A.ρ.comp N.subtype)).neg_mem hc⟩,
      IsLocallyConstant.const _⟩
  have hw : ((cochainsComplex (A.quotientToInvariants N)).d 1 (1 + 1)).hom w =
      tgCochain (isCocycleOne_cocycleOneApply A N z) hlift hYc - Zf := by
    apply Subtype.ext
    funext cc
    apply Subtype.ext
    have hd := congrArg Subtype.val (cochainsComplex_d_one_apply (A.quotientToInvariants N) w cc)
    refine hd.trans ?_
    have hq := quotientToInvariants_ρ_apply_coe (A := A) (N := N) (cc 0)
      ⟨-c, (Representation.invariants (A.ρ.comp N.subtype)).neg_mem hc⟩
    simp only [Submodule.coe_add, Submodule.coe_sub]
    change _ - (-c) + (-c) = tgDiff A Y (cc 0).out (cc 1).out - ((Zf.1 cc : _) : A)
    rw [hq, hYdiff]
    have ecc : ![((cc 0).out : G ⧸ N), ((cc 1).out : G ⧸ N)] = cc := by
      funext i
      fin_cases i <;> exact QuotientGroup.out_eq' _
    simp only [ZA, ecc, map_neg]
    abel
  have e := cohomologyπ_cocycleOf_eq 1 Zf _ (iCycles_d_apply _ 2 3 ζ) (tgCochain_d _ hlift hYc) w hw
  refine e.trans ?_
  congr 1
  rw [cocycleOf_eq_iff]
end GroundTheory.ProfCoh
