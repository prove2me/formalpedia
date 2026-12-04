-- Prove2me | solution 1 for Formalism.L2.Col.clS_G_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:44:50.315089+00:00
-- url     : https://prove2.me/submissions/b24e6a77-2035-44fd-b3e6-0b004a8b50d8

import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_1f.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnfoldingEquivalence_CompSymmComp
import Definitions.hex_15.hex_c8.Def_Formalism_LocalToGlobal_Columns_FreePointColumnFormula
import Theorems.hex_a9.hex_f9.Thm_Formalism_L2_Col_free_point_column_formula
import Theorems.hex_7d.hex_4c.Thm_Formalism_L2_Col_clS_bd_mono
import Theorems.hex_e2.hex_ee.Thm_Formalism_L2_Col_clS_bd_int
import Theorems.hex_2a.hex_95.Thm_Formalism_L2_Col_clS_bd_neg
import Theorems.hex_30.hex_b6.Thm_Formalism_L2_Col_clS_chArg_add
import Theorems.hex_f1.hex_32.Thm_Formalism_L2_Col_clS_chArg_bd
import Theorems.hex_3b.hex_0f.Thm_Formalism_L2_Col_clS_int_of_div
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_08.hex_70.Thm_Formalism_L2_Col_ciIntAt_neg
import Theorems.hex_61.hex_43.Thm_Formalism_L2_Col_ciIntAt_zero
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Classical
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ} {K : Type} [Field K] {n' n c : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hq0 : (q : E) ≠ 0) (psi : E → K) {D a b B : ℕ}
    (hadd : ∀ x y : E, IntAt P ((q : E) ^ D * x) → IntAt P ((q : E) ^ D * y) → psi (x + y) = psi x * psi y)
    (hint : ∀ x : E, IntAt P x → psi x = 1) (Ψ : Loc.SF E K (n' + (c + 1)) (n + c))
    (hsupp : ∀ x, Ψ x ≠ 0 → ∀ s l, IntAt P ((q : E) ^ a * x (Pi.single s 1) l)) (haD : a ≤ D)
    (hinv : ∀ x z, (∀ s l, IntAt P (((q : E) ^ b)⁻¹ * z (Pi.single s 1) l)) → Ψ (x + z) = Ψ x) (hB : b ≤ B) (yj : HomE E n' n)
    (u v : Loc.FC n' (c + 1) n c → E) (huv : ∀ p, IntAt P ((v p - u p) / (q : E) ^ B)) : clS_G psi Ψ yj v = clS_G psi Ψ yj u := by
  have hZ : ∀ s l, (Loc.xx1 yj v - Loc.xx1 yj u) (Pi.single s 1) l =
      if hf : Loc.IsFree n' n c l.1 s.1 then v ⟨(l, s), hf⟩ - u ⟨(l, s), hf⟩ else 0 := by
    intro s l
    rw [LinearMap.sub_apply, Pi.sub_apply, free_point_column_formula, free_point_column_formula]
    split_ifs
    · rfl
    · rw [sub_self]
  have hZi : ∀ s l, IntAt P ((Loc.xx1 yj v - Loc.xx1 yj u) (Pi.single s 1) l) := by
    intro s l
    rw [hZ]
    split_ifs with hf
    · exact clS_int_of_div hq0 (huv _)
    · exact ciIntAt_zero
  have hZb : ∀ s l, IntAt P (((q : E) ^ b)⁻¹ * (Loc.xx1 yj v - Loc.xx1 yj u) (Pi.single s 1) l) := by
    intro s l
    rw [hZ]
    split_ifs with hf
    · have e : ((q : E) ^ b)⁻¹ * (v ⟨(l, s), hf⟩ - u ⟨(l, s), hf⟩) = (q : E) ^ (B - b) * ((v ⟨(l, s), hf⟩ - u ⟨(l, s), hf⟩) / (q : E) ^ B) := by
        have e2 : (q : E) ^ B = (q : E) ^ (B - b) * (q : E) ^ b := by rw [← pow_add, Nat.sub_add_cancel hB]
        rw [e2]
        field_simp
      rw [e]
      exact clS_bd_int _ (huv _)
    · rw [mul_zero]
      exact ciIntAt_zero
  have hv : Loc.xx1 yj v = Loc.xx1 yj u + (Loc.xx1 yj v - Loc.xx1 yj u) := by abel
  have hΨ : Ψ (Loc.xx1 yj v) = Ψ (Loc.xx1 yj u) := by
    rw [hv]
    exact hinv _ _ hZb
  unfold clS_G
  rw [hΨ]
  by_cases h0 : Ψ (Loc.xx1 yj u) = 0
  · rw [h0, zero_mul, zero_mul]
  · congr 1
    have hζ : IntAt P (Loc.chArg (n' := n') (c' := c + 1) (n := n) (c := c) (Loc.xx1 yj v - Loc.xx1 yj u)) := by
      have h1 : IntAt P ((q : E) ^ 0 * Loc.chArg (n' := n') (c' := c + 1) (n := n) (c := c) (Loc.xx1 yj v - Loc.xx1 yj u)) :=
        clS_chArg_bd fun s l => by
          rw [pow_zero, one_mul]
          exact hZi s l
      rwa [pow_zero, one_mul] at h1
    rw [hv, clS_chArg_add, neg_add, hadd _ _ (clS_bd_neg (clS_bd_mono (clS_chArg_bd (hsupp _ h0)) haD)) (clS_bd_neg (clS_bd_int _ hζ)),
      hint _ (ciIntAt_neg hζ), mul_one]
end Formalism.L2.Col
