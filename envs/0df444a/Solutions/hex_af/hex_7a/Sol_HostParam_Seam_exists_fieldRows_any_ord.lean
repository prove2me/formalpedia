-- Prove2me | solution 1 for HostParam.Seam.exists_fieldRows_any_ord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:53:39.816969+00:00
-- url     : https://prove2.me/submissions/9129146b-61ee-48d5-bf68-b299f012af47

import Definitions.hex_92.hex_b4.Def_Development_AutomorphicArithmetic_CoprimeRanks_SecondSetNoRelation
import Definitions.hex_86.hex_4c.Def_Development_AutomorphicArithmetic_CoprimeRanks_AnyFramewindow
import Definitions.hex_55.hex_a4.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_ExistsHostAxEven
import Definitions.hex_7e.hex_d0.Def_Development_AutomorphicArithmetic_CoprimeRanks_FieldAny
import Theorems.hex_51.hex_ee.Thm_Formalism_HC_CharData_exists_sqq
import Theorems.hex_0f.hex_c3.Thm_Formalism_HC_CharData_muPM
import Theorems.hex_33.hex_0f.Thm_Formalism_HC_EvenData_exact
import Theorems.hex_af.hex_bd.Thm_Formalism_HC_EvenData_exists_sqq
import Theorems.hex_93.hex_2a.Thm_Formalism_HC_EvenData_muPM
import Theorems.hex_52.hex_3d.Thm_Formalism_HC_EvenData_o_eq
import Theorems.hex_08.hex_07.Thm_Formalism_HC_EvenData_psQ
import Theorems.hex_b1.hex_88.Thm_Formalism_HC_EvenData_twoGroup
import Theorems.hex_e6.hex_55.Thm_Formalism_HC_EvenGrp_QS_le
import Theorems.hex_19.hex_0e.Thm_Formalism_HC_EvenGrp_coprimeFifteen_of_coprime
import Theorems.hex_bf.hex_b6.Thm_Formalism_HC_EvenGrp_exact
import Theorems.hex_7a.hex_e3.Thm_Formalism_HC_EvenGrp_exceptional_character_condition
import Theorems.hex_33.hex_b7.Thm_Formalism_HC_EvenGrp_exists_sqq
import Theorems.hex_ef.hex_ed.Thm_Formalism_HC_EvenGrp_keptEqChat
import Theorems.hex_0f.hex_4a.Thm_Formalism_HC_EvenGrp_keptInXp
import Theorems.hex_8e.hex_2c.Thm_Formalism_HC_EvenGrp_muPM
import Theorems.hex_97.hex_0b.Thm_Formalism_HC_EvenGrp_o_eq
import Theorems.hex_f4.hex_fb.Thm_Formalism_HC_EvenGrp_psQ
import Theorems.hex_e6.hex_c2.Thm_Formalism_HC_EvenGrp_twoGroup
import Theorems.hex_e2.hex_fa.Thm_Formalism_HC_Frame_two_pow_le_ord
import Theorems.hex_bc.hex_b4.Thm_Formalism_HC_ModData_exact
import Theorems.hex_b1.hex_2d.Thm_Formalism_HC_ModData_exists_sqq
import Theorems.hex_21.hex_36.Thm_Formalism_HC_ModData_muPM
import Theorems.hex_48.hex_54.Thm_Formalism_HC_ModData_o_eq
import Theorems.hex_bb.hex_df.Thm_Formalism_HC_ModData_psQ
import Theorems.hex_41.hex_c6.Thm_Formalism_HC_ModData_twoGroup
import Theorems.hex_dc.hex_3a.Thm_HostParam_Seam_anyFrame_window

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField Formalism.FrobeniusOrbits Formalism.HC
noncomputable section
namespace HostParam.Seam
variable {M : ℕ} [NeZero M] (Ξ : Subgroup (DirichletCharacter ℂ M))
private theorem conductor_divisor_bounds {φ : Frame} {H : HostRaw φ} {e b : ℕ} (hQ : H.QS ∣ Nat.lcm (2 ^ (e + 2)) M) (hb : 4 * M ≤ b) :
    (∀ l : ℕ, l.Prime → l ≠ 2 → l ∣ H.QS → l ∣ M ∧ 4 * l ≤ b) ∧ H.QS ≤ 4 * M * 2 ^ e := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have h1 := hQ.trans (Nat.lcm_dvd_mul _ _)
  refine ⟨fun l hl h2 h => ?_, (Nat.le_of_dvd (by positivity) h1).trans (le_of_eq (by ring))⟩
  have h3 : l ∣ M := (hl.dvd_mul.1 (h.trans h1)).resolve_left fun h4 =>
    h2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).1 (hl.dvd_of_dvd_pow h4))
  have := Nat.le_of_dvd hM h3
  exact ⟨h3, by omega⟩
end HostParam.Seam
end
end

set_option autoImplicit false
open NumberField Formalism.FrobeniusOrbits Formalism.HC
noncomputable section
open HostParam HostParam.Seam
variable {M : ℕ} [NeZero M] (Ξ : Subgroup (DirichletCharacter ℂ M))
namespace HostParam.Seam
theorem _root_.solution {e q d b : ℕ} (hH : HostHyp q d) (hq3 : q ≠ 3) (hc : Nat.Coprime M (q * d))
    (he : 4 * M ≤ 2 ^ e) (ho : Nat.card Ξ ^ 64 ≤ 2 ^ e) (hb : 4 * M ≤ b)
    (hs : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ b → jacobiSym (-(d : ℤ)) p = 1) :
    ∃ (φ : Frame) (H : HostAx φ), φ.ord = (AnyGrp.frame Ξ e).ord ∧ φ.e = e ∧ H.q = q ∧ H.d = d ∧ φ.o = Nat.card Ξ ∧ FieldRows H.toHostRaw b ∧
      H.QS ∣ Nat.lcm (2 ^ (e + 2)) M ∧ H.QS ≤ 4 * M * φ.ord ∧
      H.KeptInXp (Level.ofSub Ξ).KEPT ∧ H.ExceptionalCharacterKept (Level.ofSub Ξ).KEPT (Level.ofSub Ξ).psK ∧
      (Nat.Coprime M 15 → H.CoprimeFifteen) ∧ ((∃ j : ℕ, Nat.card Ξ = 2 ^ j) → φ.TwoGroup) ∧
      ((∀ χ ∈ Ξ, χ.Even) → H.MuPM ∧ H.KeptEqChat (Level.ofSub Ξ).KEPT) := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have he2 : 2 ≤ e := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℕ) < 2)).1 (by omega)
  have hs' : ∀ l : ℕ, l.Prime → l ≠ 2 → l ∣ M → jacobiSym (-(d : ℤ)) l = 1 := fun l hl h2 h =>
    hs l hl h2 (by have := Nat.le_of_dvd hM h; omega)
  have fin : ∀ {φ : Frame} {H : HostRaw φ}, φ.e = e → H.QS ≤ 4 * M * 2 ^ e → H.QS ≤ 4 * M * φ.ord := fun {φ H} h1 h2 =>
    h2.trans (Nat.mul_le_mul_left _ (h1 ▸ φ.two_pow_le_ord))
  by_cases hev : ∀ χ ∈ Ξ, χ.Even
  · obtain ⟨r1, r2⟩ := conductor_divisor_bounds (H := EvenGrp.host Ξ e hev hH hc he2 hs') (EvenGrp.QS_dvd Ξ e) hb
    exact ⟨_, HostAx.ofRaw (EvenGrp.host Ξ e hev hH hc he2 hs'), (anyFrame_window Ξ).2.1 e hev, rfl, rfl, rfl,
      EvenGrp.o_eq Ξ e hev,
      ⟨EvenGrp.psQ Ξ e hev hH hc he2 hs', EvenGrp.exists_sqq Ξ e hev hH hc he2 hs', EvenGrp.exact Ξ e hev hH hc he2 hs',
        EvenGrp.QS_le Ξ e hev he, by rw [EvenGrp.o_eq]; exact ho, hq3, hs, fun l h1 h2 h3 => (r1 l h1 h2 h3).2⟩,
      EvenGrp.QS_dvd Ξ e, fin rfl r2, EvenGrp.keptInXp Ξ e hev hH hc he2 hs', EvenGrp.exceptional_character_condition Ξ e hev hH hc he2 hs',
      EvenGrp.coprimeFifteen_of_coprime Ξ e hev hH hc he2 hs', EvenGrp.twoGroup Ξ e hev,
      fun _ => ⟨EvenGrp.muPM Ξ e hev hH hc he2 hs' hq3, EvenGrp.keptEqChat Ξ e hev hH hc he2 hs'⟩⟩
  · obtain ⟨r1, r2⟩ := conductor_divisor_bounds (H := AnyGrp.host Ξ e hH hc he2 hs') (EvenGrp.QS_dvd Ξ e) hb
    exact ⟨_, HostAx.ofRaw (AnyGrp.host Ξ e hH hc he2 hs'), rfl, rfl, rfl, rfl, AnyGrp.o_eq Ξ e,
      ⟨AnyGrp.psQ Ξ e hH hc he2 hs', AnyGrp.exists_sqq Ξ e hH hc he2 hs', AnyGrp.exact Ξ e hH hc he2 hs',
        AnyGrp.QS_le Ξ e he, by rw [AnyGrp.o_eq]; exact ho, hq3, hs, fun l h1 h2 h3 => (r1 l h1 h2 h3).2⟩,
      EvenGrp.QS_dvd Ξ e, fin rfl r2, AnyGrp.keptInXp Ξ e hH hc he2 hs', AnyGrp.exceptional_character_condition Ξ e hH hc he2 hs',
      AnyGrp.coprimeFifteen_of_coprime Ξ e hH hc he2 hs', AnyGrp.twoGroup Ξ e, fun h => absurd h hev⟩
end HostParam.Seam
