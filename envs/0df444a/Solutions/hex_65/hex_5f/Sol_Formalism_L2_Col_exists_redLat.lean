-- Prove2me | solution 1 for Formalism.L2.Col.exists_redLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T07:07:45.10179+00:00
-- url     : https://prove2.me/submissions/66f5650c-ab0c-495a-ac24-69a7fd5e003e

import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount
import Theorems.hex_c7.hex_ba.Thm_Formalism_L2_Col_hcnt_max_smul_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_7b.hex_67.Thm_Formalism_L2_Col_atW_finite
import Theorems.hex_7e.hex_c0.Thm_Formalism_L2_Col_atW_free
import Theorems.hex_5a.hex_08.Thm_Formalism_L2_Col_finrank_atW
import Theorems.hex_90.hex_97.Thm_Formalism_L2_Col_le_atW
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {N : Submodule (𝓞 E) (Sp E n)} (hlat : Submodule.IsLattice E N)
    (Q : HeightOneSpectrum (𝓞 E)) :
    ∃ ρ : N →ₗ[𝓞 E] (Fin n → 𝓞 E ⧸ Q.asIdeal), Function.Surjective ρ ∧
      LinearMap.ker ρ = (Q.asIdeal • N).comap N.subtype := by
  have := Q.isMaximal
  have hfr : finrank (Ow Q) (atW Q N) = n := by
    rw [finrank_atW Q hlat.fg, hlat.span_eq_top, finrank_top]
    exact Module.finrank_fin_fun E
  have := atW_finite Q hlat.fg
  have := atW_free Q hlat.fg
  let b : Basis (Fin n) (Ow Q) (atW Q N) := finBasisOfFinrankEq _ _ hfr
  let e := IsLocalization.AtPrime.equivQuotMaximalIdeal Q.asIdeal (Ow Q)
  have he : ∀ a : 𝓞 E, e.symm (Ideal.Quotient.mk _ (algebraMap (𝓞 E) (Ow Q) a)) = Ideal.Quotient.mk _ a := by
    intro a
    rw [← IsLocalization.AtPrime.equivQuotMaximalIdeal_apply_mk Q.asIdeal (Ow Q) a]
    exact e.symm_apply_apply _
  let inc : N → atW Q N := fun x => ⟨x.1, le_atW Q N x.2⟩
  have hinc_add : ∀ x y, inc (x + y) = inc x + inc y := fun _ _ => rfl
  have hinc_smul : ∀ (a : 𝓞 E) x, inc (a • x) = algebraMap (𝓞 E) (Ow Q) a • inc x := fun a x =>
    Subtype.ext (algebraMap_smul (Ow Q) a x.1).symm
  let ρ : N →ₗ[𝓞 E] (Fin n → 𝓞 E ⧸ Q.asIdeal) :=
    { toFun := fun x j => e.symm (Ideal.Quotient.mk _ (b.equivFun (inc x) j))
      map_add' := fun x y => funext fun j => by
        simp only [hinc_add, map_add, Pi.add_apply]
      map_smul' := fun a x => funext fun j => by
        simp only [hinc_smul, map_smul, Pi.smul_apply, smul_eq_mul, map_mul, he, RingHom.id_apply]
        rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq] }
  have hρ : ∀ x j, ρ x j = e.symm (Ideal.Quotient.mk _ (b.equivFun (inc x) j)) := fun _ _ => rfl
  refine ⟨ρ, ?_, ?_⟩
  · intro c
    choose a ha using fun j => Ideal.Quotient.mk_surjective (c j)
    obtain ⟨s, hs, hsy⟩ := mem_atW_iff.1 (b.equivFun.symm fun j => algebraMap (𝓞 E) (Ow Q) (a j)).2
    obtain ⟨t, p, hp, hts⟩ := Q.isMaximal.exists_inv hs
    refine ⟨t • ⟨_, hsy⟩, funext fun j => ?_⟩
    have h1 : inc (t • ⟨_, hsy⟩) = algebraMap (𝓞 E) (Ow Q) (t * s) •
        b.equivFun.symm fun j => algebraMap (𝓞 E) (Ow Q) (a j) := by
      rw [hinc_smul, map_mul, mul_smul]
      congr 1
      exact Subtype.ext (algebraMap_smul (Ow Q) s _).symm
    rw [hρ, h1, map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul, ← map_mul, he, map_mul, ha]
    have h2 : Ideal.Quotient.mk Q.asIdeal (t * s) = 1 := by
      rw [← map_one (Ideal.Quotient.mk Q.asIdeal), ← hts, map_add, Ideal.Quotient.eq_zero_iff_mem.2 hp, add_zero]
    rw [h2, one_mul]
  · apply le_antisymm
    · intro x hx
      rw [Submodule.mem_comap, Submodule.subtype_apply]
      have hr : ∀ j, b.equivFun (inc x) j ∈ IsLocalRing.maximalIdeal (Ow Q) := by
        intro j
        have h0 : ρ x j = 0 := by rw [LinearMap.mem_ker.1 hx]; rfl
        rw [hρ, map_eq_zero_iff _ e.symm.injective] at h0
        exact Ideal.Quotient.eq_zero_iff_mem.1 h0
      have hsum : x.1 = ∑ j, b.equivFun (inc x) j • (b j : Sp E n) := by
        have := congrArg Subtype.val (b.sum_equivFun (inc x))
        rw [Submodule.coe_sum] at this
        exact this.symm
      have hmem : x.1 ∈ atW Q (Q.asIdeal • N) := by
        rw [hsum]
        exact Submodule.sum_mem _ fun j _ => hcnt_max_smul_mem Q (hr j) (b j).2
      obtain ⟨s, hs, hsx⟩ := mem_atW_iff.1 hmem
      exact mem_smul_of_loc x.2 hs hsx
    · have h1 : Q.asIdeal • N ≤ (LinearMap.ker ρ).map N.subtype := by
        rw [Submodule.smul_le]
        intro r hr y hy
        refine ⟨r • ⟨y, hy⟩, ?_, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, map_smul]
        funext k
        rw [Pi.smul_apply, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
          Ideal.Quotient.eq_zero_iff_mem.2 hr, zero_mul]
        rfl
      intro x hx
      obtain ⟨x', hx', hxx⟩ := h1 hx
      rwa [← Subtype.ext hxx]
end Formalism.L2.Col
