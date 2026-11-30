-- Prove2me | solution 1 for GlobalTheory.thetaSys_FF_mem_finite_perp_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:46:27.988136+00:00
-- url     : https://prove2.me/submissions/4b73b6c6-0ba9-4def-8833-a878a54ccdde

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_21.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSysFFMemFinitePerpProj
import Theorems.hex_b9.hex_da.Thm_GlobalTheory_ThetaProj_eStd_swap
import Theorems.hex_a0.hex_75.Thm_GlobalTheory_ThetaProj_exists_eStd_eq
import Theorems.hex_d1.hex_56.Thm_GlobalTheory_ThetaProj_exists_retraction
import Theorems.hex_92.hex_19.Thm_GlobalTheory_ThetaProj_nsmul_eq_zero_of_forall_char
import Theorems.hex_18.hex_5e.Thm_GlobalTheory_ThetaProj_sum_ext_char_smul
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d1.hex_8d.Thm_GlobalTheory_ZModPerp_exists_dual_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory
open ThetaProj
namespace GlobalTheory
theorem _root_.solution :
    ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω),
      (∀ T c k, S.FF T c k ∈ S.R) ∧ Set.Finite {x : Ω | ∃ T c k, x = S.FF T c k} ∧
      (∀ H, S.perp (S.perp H) = H) ∧
      ∀ (T T' : AddSubgroup S.Gam) (h : T' ≤ T), S.IsoFree T → S.IsoFree T' →
        ∀ (c' : T' →+ ZMod S.N), S.proj T' c' =
          ∑ᶠ c ∈ {c : T →+ ZMod S.N | c.comp (AddSubgroup.inclusion h) = c'}, S.proj T c := by
  intro o Ω _ _ _ hA S
  have hN := S.N_ge
  have hr := S.r_pos
  have : NeZero S.N := ⟨by omega⟩
  have : NeZero (S.r * S.N) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have : NeZero ((S.r * S.N) ^ 2) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
  have : IsDomain o := hA.inj.isDomain _
  refine ⟨fun T c k => ?_, ?_, fun H => ?_, fun T T' h hT hT' c' => ?_⟩
  · have := Fintype.ofFinite T
    rw [ThetaSys.FF, finsum_eq_sum_of_fintype]
    exact S.R.sum_mem fun t _ => S.R.mul_mem (S.R.algebraMap_mem _)
      (S.R.sum_mem fun j _ => S.R.mul_mem (S.R.algebraMap_mem _) (S.ev_mem _ _))
  · have : Finite (AddSubgroup S.Gam) := Finite.of_injective _ SetLike.coe_injective
    have : ∀ T : AddSubgroup S.Gam, Finite (T →+ ZMod S.N) := fun T => DFunLike.finite _
    refine (Set.finite_range fun x : Σ T : AddSubgroup S.Gam,
      (T →+ ZMod S.N) × (S.J × (T → ZMod ((S.r * S.N) ^ 2))) => S.FF x.1 x.2.1 x.2.2).subset ?_
    rintro x ⟨T, c, k, rfl⟩
    exact ⟨⟨T, c, k⟩, rfl⟩
  · refine le_antisymm (fun x hx => ?_) fun x hx y hy => ?_
    · by_contra hxH
      let H' : Submodule (ZMod (S.r * S.N)) S.Gam := AddSubgroup.toZModSubmodule _ H
      obtain ⟨f, hf⟩ := ZModPerp.exists_dual_ne_zero (n := S.r * S.N) (q := H'.mkQ x)
        (fun h0 => hxH ((Submodule.Quotient.mk_eq_zero H').mp h0))
      obtain ⟨b, hb⟩ := exists_eStd_eq _ _ (f ∘ₗ H'.mkQ)
      have hb' : b ∈ S.perp H := fun y hy => by
        rw [hb, LinearMap.comp_apply, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero H').mpr hy, map_zero]
      have h1 : eStd S.g _ x b = 0 := hx b hb'
      rw [eStd_swap, neg_eq_zero, hb] at h1
      exact hf h1
    · rw [eStd_swap, hy x hx, neg_zero]
  · obtain ⟨d, ⟨e⟩⟩ := hT.2
    obtain ⟨d', ⟨e'⟩⟩ := hT'.2
    obtain ⟨p, hp⟩ := exists_retraction T' e'
    have hζ : IsPrimitiveRoot S.ζN S.N :=
      S.prim.pow (NeZero.pos _) (by ring)
    let χ : AddChar (ZMod S.N) o := AddChar.zmodChar S.N hζ.pow_eq_one
    have hχ : ∀ a, χ a = 1 → a = 0 := fun a ha =>
      ((AddChar.zmodChar_primitive_of_primitive_root S.N hζ).zmod_char_eq_one_iff S.N a).mp ha
    let _ : Module (ZMod (S.r * S.N)) T := AddCommGroup.zmodModule fun x => Subtype.ext (by
      rw [AddSubgroup.coe_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod (S.r * S.N)), ZMod.natCast_self,
        zero_smul]
      rfl)
    obtain ⟨h1, h2⟩ := sum_ext_char_smul (AddSubgroup.inclusion h) (p.comp T.subtype)
      (fun a => hp a) χ hχ (fun t : T => S.ρ t) (fun a u hu => by
        have hu' : S.r • (u : S.Gam) = 0 :=
          congrArg Subtype.val (nsmul_eq_zero_of_forall_char (r := S.r) u hu)
        rw [AddSubgroup.coe_add, ← S.ρ_add _ _ (by
          rw [hT.1 (AddSubgroup.inclusion h a).2 u u.2, smul_zero]), S.ρ_one _ hu', _root_.mul_one]) c'
    have hu : IsUnit (Nat.card T : o) := by
      rw [Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.cast_pow]
      exact S.unit.pow _
    have hfin : Finite (T →+ ZMod S.N) := DFunLike.finite _
    have h3 : ∑ᶠ c ∈ {c : T →+ ZMod S.N | c.comp (AddSubgroup.inclusion h) = c'}, S.proj T c
        = Ring.inverse (Nat.card T : o) •
          ∑ᶠ c ∈ {c : T →+ ZMod S.N | c.comp (AddSubgroup.inclusion h) = c'},
            ∑ᶠ t : T, χ (-c t) • S.ρ t := by
      rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _),
        finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _), Finset.smul_sum]
      rfl
    rw [h3, h2, smul_smul]
    rw [h1, Nat.cast_mul] at hu ⊢
    rw [Ring.mul_inverse_rev' (Commute.all _ _), mul_right_comm,
      Ring.inverse_mul_cancel _ (isUnit_of_mul_isUnit_right hu), _root_.one_mul]
    rfl
end GlobalTheory
