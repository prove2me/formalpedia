-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.w_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:34:36.672135+00:00
-- url     : https://prove2.me/submissions/9dcc1543-30ed-4a73-bed7-fa61643ef716

import Definitions.hex_4e.hex_75.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantUniformizer
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_92.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfB
import Definitions.hex_37.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrobPiNPf
import Definitions.hex_1e.hex_f6.Def_Formalism_PadicSubsetSums_StableGradedCounts_ARCReuse
import Definitions.hex_d8.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_WLocal
import Theorems.hex_5f.hex_b3.Thm_Formalism_MainNotions_N_Ln34_w_div
import Theorems.hex_f1.hex_90.Thm_Formalism_MainNotions_N_Ln34_w_local
import Theorems.hex_a5.hex_03.Thm_Formalism_MainNotions_N_Ln34_w_avg
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_57.hex_f9.Thm_Formalism_MainNotions_N_Ln34_frobpin_sK_pos
import Theorems.hex_06.hex_c3.Thm_Formalism_MainNotions_N_Ln34_gradNPf_hyps
import Theorems.hex_32.hex_d1.Thm_Formalism_MainNotions_N_Ln34_gradNPf_unit_nat
import Theorems.hex_c7.hex_2e.Thm_Formalism_MainNotions_N_Ln34_gradNPf_unit_one_add
import Theorems.hex_84.hex_37.Thm_Formalism_MainNotions_N_Ln34_mem_NcS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
set_option maxHeartbeats 1000000
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution : Formalism.MainNotions.N.Ln34.WStep := by
  intro D HW F Cm CA CB CK hA l hlp hl K LL hG π' E hR T₁ T₂ Fm h' hT₁ hT₂ hOnto hJ
  have hpl : ((D.loc l).PD K).p = l := (D.loc l).PD_p K
  have hp : ((D.loc l).PD K).p ≠ 2 := by rw [hpl]; exact hl
  have hs : 1 ≤ sK l K := frobpin_sK_pos hl K LL hG
  have hs1 : ((HW l).W K 1 LL hG).s = 1 := (HW l).W_s K 1 LL hG
  have hl2 : 2 ≤ l := hlp.out.two_le
  obtain ⟨f, t, x, u, hu, hxu, hf, ht, hEE, hπΔ, hγ₂, -, hP⟩ :=
    gradNPf_hyps D HW F Cm hA.1 l hl K LL hG π' E hR T₂ hT₂ hs
  obtain ⟨_, _, _, _, -, -, -, -, -, -, hγ₁, -, -⟩ :=
    gradNPf_hyps D HW F Cm hA.1 l hl K LL hG π' E hR T₁ hT₁ hs
  have hι : Function.Injective (algebraMap ↥(OL LL) ↥LL.1) := Subtype.val_injective
  have hRv : ∀ y : ↥LL.1, 0 ≤ (D.loc l).v LL y ↔ ∃ a : ↥(OL LL), algebraMap ↥(OL LL) ↥LL.1 a = y := by
    intro y
    rw [(D.loc l).v_O LL y]
    exact ⟨fun h => ⟨⟨y, h⟩, rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩
  have hlv : (D.loc l).v LL (l : ↥LL.1) = 1 := (D.loc l).v_l LL
  have hlO : (D.loc l).v LL (algebraMap ↥(OL LL) ↥LL.1 (l : ↥(OL LL))) = 1 := by
    rw [map_natCast]
    exact hlv
  have hxU : IsUnit x := by
    have h1 := gradNPf_unit_one_add ((D.loc l).v LL) (algebraMap ↥(OL LL) ↥LL.1) hι hRv
      (l : ↥(OL LL)) u hlO
    rwa [show 1 + (l : ↥(OL LL)) * u = x by linear_combination -hxu] at h1
  have hl0 : (l : ↥(OL LL)) ≠ 0 := by
    intro h0
    rw [h0, map_zero, AddValuation.map_zero] at hlO
    exact WithTop.top_ne_one hlO
  obtain ⟨w, hw⟩ := hR.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, h9W, -⟩ := hA.1 l K 1 LL hG
  have hcard : ((HW l).W K 1 LL hG).DelF.card = sK l K := by
    rw [(h9W T₂ hT₂ hs1 hp).1, hpl]
  have hsl : ¬ l ∣ sK l K :=
    Nat.not_dvd_of_pos_of_lt hs (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
  have hunit : IsUnit ((sK l K : ℕ) : ↥(OL LL)) :=
    gradNPf_unit_nat ((D.loc l).v LL) (algebraMap ↥(OL LL) ↥LL.1) hι hRv l hlp.out hlv (sK l K) hsl
  set d₀ : ↥(OL LL) := ((hunit.unit⁻¹ : (↥(OL LL))ˣ) : ↥(OL LL)) with hd₀def
  have hd₀ : d₀ * (((HW l).W K 1 LL hG).DelF.card : ↥(OL LL)) = 1 := by
    rw [hcard, hd₀def]; exact hunit.val_inv_mul
  set a' : ℕ := ⌈(((finrank ↥(K0 K) ↥K.1 * ⨆ _j : ZMod (finrank ℚ_[l] ↥(K0 K)), (h' + h') : ℕ)) : ℚ) /
      ((((D.loc l).PD K).p : ℚ) - 1)⌉₊ with ha'
  set r : ℝ := (2 * eK K * h' : ℝ) / ((l : ℝ) - 1) with hr
  have hae : a' = ⌈r⌉₊ := by
    rw [ha', ciSup_const, hpl]
    set q : ℚ := (((eK K * (h' + h') : ℕ)) : ℚ) / ((l : ℚ) - 1) with hq
    have hqr : ((q : ℚ) : ℝ) = r := by rw [hq, hr]; push_cast; ring
    apply le_antisymm
    · rw [Nat.ceil_le]
      have h1 : ((q : ℚ) : ℝ) ≤ ((⌈r⌉₊ : ℕ) : ℝ) := by rw [hqr]; exact Nat.le_ceil r
      exact_mod_cast h1
    · rw [Nat.ceil_le, ← hqr]
      exact_mod_cast Nat.le_ceil q
  have hL := hA.2.2.2.2.2.1 l K 1 LL hG T₁ T₂ Fm (fun _ => h') (fun _ => h') hT₁ hT₂
  have h3 : ∀ c, ∀ y ∈ NcS ((HW l).W K 1 LL hG) T₂ c,
      π' ^ a' • y ∈ (((HW l).W K 1 LL hG).Nl T₁ c).map (Formalism.MainNotions.DeltaInvariantLattices.mapA _ Fm) := by
    intro c y hy
    obtain ⟨hyN, hyΔ, hyl⟩ := (mem_NcS _ T₂ c y).1 hy
    exact (hL hOnto (fun τ i _ => hJ τ)).2 hs1 π' hR.1 ⟨w, by rw [hw, hpl]⟩ c y
      (Submodule.mem_map.2 ⟨y, hyN, by rw [LinearMap.smul_apply, LinearMap.id_apply, hyl]⟩)
      (fun δ hδ => by rw [hyΔ δ hδ, sub_self]; exact Submodule.zero_mem _)
  have hW1 := w_avg _ T₁ T₂ Fm π' hπΔ a' d₀ hd₀ h3
  have hd : ∀ k ∈ Finset.range (2 * a'),
      (∏ m ∈ (Finset.range (2 * a')).erase k, ((x ^ sK l K) ^ k - (x ^ sK l K) ^ m)) ∣
        (l : ↥(OL LL)) ^ rhoA l (eK K) h' := by
    intro k hk
    have e : rhoA l (eK K) h' = 2 * a' - 1 + padicValNat l (2 * a' - 1).factorial := by
      rw [hae]; rfl
    rw [e]
    exact w_div (x ^ sK l K) (l : ↥(OL LL)) (hxU.pow _) l hP a' k (Finset.mem_range.1 hk)
  intro c y hy
  rw [hpl]
  exact w_local _ T₁ T₂ Fm π' f t (x ^ sK l K) ((l : ↥(OL LL)) ^ rhoA l (eK K) h') (sK l K) w hw hR.1
    hπΔ hEE hf ht hγ₁ hγ₂ a' hW1 hd (pow_ne_zero _ hl0) c y hy
end Formalism.MainNotions.N.Ln34
