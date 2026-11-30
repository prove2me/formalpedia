-- Prove2me | solution 1 for Formalism.ExponentWindows.G.BR.core_mpr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:52:42.444802+00:00
-- url     : https://prove2.me/submissions/34a24625-cf65-4d06-9a1e-a0b663dea743

import Mathlib
import Definitions.hex_68.hex_8b.Def_Formalism_DistinguishedUnitIdeals_BridgeLevelOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Definitions.hex_3b.hex_31.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_UnivPart
import Definitions.hex_36.hex_7f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge
import Theorems.hex_76.hex_ca.Thm_Formalism_ExponentWindows_G_BR_alg_ne
import Theorems.hex_91.hex_b2.Thm_Formalism_ExponentWindows_G_BR_st_mono
import Theorems.hex_0a.hex_cd.Thm_Formalism_ExponentWindows_G_BR_wp_mono
import Theorems.hex_4b.hex_10.Thm_Formalism_ExponentWindows_G_BR_shift_iff
import Theorems.hex_86.hex_9a.Thm_Formalism_ExponentWindows_G_BR_isUnit_C_alg
import Theorems.hex_a3.hex_a8.Thm_Formalism_ExponentWindows_G_BR_cst_mem_wp
import Theorems.hex_4b.hex_2c.Thm_Formalism_ExponentWindows_G_BR_Fy_mem_tw
import Theorems.hex_c0.hex_1f.Thm_Formalism_ExponentWindows_G_BR_FA_zero
import Theorems.hex_5d.hex_19.Thm_Formalism_ExponentWindows_G_BR_FA_add
import Theorems.hex_f1.hex_4a.Thm_Formalism_ExponentWindows_G_BR_FA_smul
import Theorems.hex_f7.hex_3d.Thm_Formalism_ExponentWindows_G_BR_FA_cst
import Theorems.hex_24.hex_a2.Thm_Formalism_ExponentWindows_G_PT_tw_mono
import Theorems.hex_d3.hex_d6.Thm_Formalism_ExponentWindows_G_PT_unit_smul_mem
import Theorems.hex_a9.hex_d9.Thm_Formalism_ExponentWindows_G_PT_xi_mono
import Theorems.hex_bc.hex_57.Thm_Formalism_ExponentWindows_G_xi_module_structure


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices PT
open Formalism.ExponentWindows.G.BR
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
  {LL : Type} [Field LL] [Algebra O LL] [IsFractionRing O LL] {Ks : Type} [CommRing Ks]
  [Algebra LL Ks] {D : Type} [AddCommGroup D] [Module LL D] {r : ℕ}
variable (lam : Fin r → D) (ρ : PowerSeries O →+* PowerSeries Ks)
variable {lam} {ρ}
namespace Formalism.ExponentWindows.G.BR
theorem _root_.solution (hϖ : Irreducible ϖ) {W : Submodule LL D} {U : Submodule O (Fin r → O)}
    (hU : ∀ v : Fin r → O, v ∈ U ↔ ∑ k, algebraMap O LL (v k) • lam k ∈ W)
    (hρ : ∀ a : O, ρ (PowerSeries.C a) = PowerSeries.C (algebraMap LL Ks (algebraMap O LL a)))
    {p : PowerSeries O} (ε : (PowerSeries Ks)ˣ) (hp : ρ p = (ε : PowerSeries Ks) * PowerSeries.X)
    (m m' : ℕ) (hm : m ≤ m') (y : Fin r → PowerSeries O)
    (h : ∃ (N : ℕ) (c z : Fin r → PowerSeries O), c ∈ ext U ∧
      PowerSeries.C (ϖ ^ N) • y = p ^ m • c + p ^ m' • z) :
    FA LL lam ρ y ∈ Xi Ks (St m m' W) := by
  obtain ⟨N, c, z, hc, he⟩ := h
  have hcW : FA LL lam ρ c ∈ Xi Ks (Wp W) := by
    clear he
    unfold ext at hc
    induction hc using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, hv, rfl⟩ := hx
      rw [FA_cst lam ρ hρ]
      exact cst_mem_wp ((hU v).1 hv)
    | zero =>
      rw [FA_zero]
      exact AddSubgroup.zero_mem _
    | add x y _ _ hx hy =>
      rw [FA_add]
      exact AddSubgroup.add_mem _ hx hy
    | smul a x _ hx =>
      rw [FA_smul]
      exact xi_module_structure LL Ks D _ (wp_mono W) _ _ hx
  have hρp : ∀ a : ℕ, ρ (p ^ a) =
      ((ε ^ a : (PowerSeries Ks)ˣ) : PowerSeries Ks) * PowerSeries.X ^ a := by
    intro a
    rw [map_pow, hp, mul_pow, Units.val_pow_eq_pow_val]
  have h1 : HahnSeries.ofPowerSeries ℤ Ks (ρ (p ^ m)) • FA LL lam ρ c ∈ Xi Ks (St m m' W) := by
    rw [hρp]
    refine xi_mono (fun i => ?_) ((shift_iff (wp_mono W) (ε ^ m) m _).2 hcW)
    simp only [Wp, St]
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega
  have h2 : HahnSeries.ofPowerSeries ℤ Ks (ρ (p ^ m')) • FA LL lam ρ z ∈ Xi Ks (St m m' W) := by
    rw [hρp]
    refine xi_mono (fun i => ?_) ((shift_iff (tw_mono 0) (ε ^ m') m' _).2 (Fy_mem_tw lam _))
    simp only [Tw, St]
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega
  have h3 : HahnSeries.ofPowerSeries ℤ Ks (ρ (PowerSeries.C (ϖ ^ N))) • FA LL lam ρ y ∈
      Xi Ks (St m m' W) := by
    rw [← FA_smul, he, FA_add, FA_smul, FA_smul]
    exact AddSubgroup.add_mem _ h1 h2
  refine unit_smul_mem (st_mono _ _ W) ?_ h3
  rw [hρ]
  exact isUnit_C_alg (alg_ne (LL := LL) hϖ N)
end Formalism.ExponentWindows.G.BR
