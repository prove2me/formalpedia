-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.xiHyp_of_stX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:22:55.845992+00:00
-- url     : https://prove2.me/submissions/33f0111b-519d-40fd-883e-cd1ce5594cbc

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_46.hex_07.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_DetMulEqSumProdMulDetSubmatrix
import Definitions.hex_57.hex_58.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ExponentInequalityNondegenerateMid
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Theorems.hex_e9.hex_b6.Thm_Formalism_MainNotions_BridgeLemma_d_two_le_b
import Theorems.hex_e1.hex_ed.Thm_Formalism_MainNotions_BridgeLemma_d_mass_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (large₂ : SizeData₂ D)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {u u' : D.what₂.Word} {C' Cl Cg cb Cu cT CT C0 A CX cX C : ℝ}
    (hH : Cnt.Hyp D large₂ u u' C' Cl Cg cb Cu cT CT C0 A)
    (hX : UnitaryVolumeMass.stX D large₂ u u' C' Cl Cg cb Cu cT CT C0 A CX cX)
    (hC : |CX| * max 1 |cX| ≤ C) (hC1 : 1 ≤ C) :
    LatticeSumBounds.XiHyp C D.R.k D.R.m D.R.f large₂.sc.b D.host.v (NT D u) (XiB D large₂ u C) := by
  have hb := d_two_le_b D large₂
  have hb1 : (1 : ℝ) ≤ large₂.sc.b := by linarith
  have hv : 1 ≤ D.host.v := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h19, _⟩ := hH.1.1
    exact h19
  have hk1 : (1 : ℝ) ≤ D.R.k := by
    have := D.R.m_add_three_le_k
    exact_mod_cast (by omega : 1 ≤ D.R.k)
  have hkv : 0 < (D.R.k : ℝ) * D.host.v := by positivity
  have hCX : 0 ≤ |CX| := abs_nonneg _
  have hcX : 0 ≤ |cX| := abs_nonneg _
  have hCXC : |CX| ≤ C := le_trans (le_mul_of_one_le_right hCX (le_max_left _ _)) hC
  have ev1 : Even (D.R.k * D.R.f) := D.R.k_even.mul_right _
  constructor
  · intro s hs2 hsk
    have hsk' : s ≤ D.R.k - 2 := by omega
    have e1 : ∀ HH Cc : ℝ, XiS D u HH Cc s = massS D s * massS D (D.R.k - s) / massS D D.R.k := by
      intro HH Cc
      unfold XiS Xi
      rw [if_pos ⟨hs2, hsk'⟩]
    refine ⟨?_, ?_⟩
    · unfold XiB; rw [e1]
      unfold massS massU
      exact div_nonneg (mul_nonneg (d_mass_nonneg _ _) (d_mass_nonneg _ _)) (d_mass_nonneg _ _)
    · have h := (hX hH).2 s hs2 hsk' 0
      rw [e1] at h
      unfold XiB; rw [e1]
      have h2 : ((D.R.k : ℝ) * D.host.v) ^ (D.R.k * D.R.f) *
          (Hb large₂.sc.b CX D.R.m D.R.f ^ CX * CX ^ (s * D.R.k * D.R.f) *
            (cX / (D.R.k * D.host.v)) ^ (D.R.k * D.R.f)) =
          Hb large₂.sc.b CX D.R.m D.R.f ^ CX * (CX ^ (s * D.R.k * D.R.f) * cX ^ (D.R.k * D.R.f)) := by
        rw [div_pow]; field_simp
      calc ((D.R.k : ℝ) * D.host.v) ^ (D.R.k * D.R.f) * (massS D s * massS D (D.R.k - s) / massS D D.R.k)
          ≤ ((D.R.k : ℝ) * D.host.v) ^ (D.R.k * D.R.f) *
            (Hb large₂.sc.b CX D.R.m D.R.f ^ CX * CX ^ (s * D.R.k * D.R.f) *
              (cX / (D.R.k * D.host.v)) ^ (D.R.k * D.R.f)) := by gcongr
        _ = Hb large₂.sc.b CX D.R.m D.R.f ^ CX * (CX ^ (s * D.R.k * D.R.f) * cX ^ (D.R.k * D.R.f)) := h2
        _ = Hb large₂.sc.b CX D.R.m D.R.f ^ CX * (|CX| ^ (s * D.R.k * D.R.f) * |cX| ^ (D.R.k * D.R.f)) := by
          rw [ev1.pow_abs, ((D.R.k_even.mul_left s).mul_right D.R.f).pow_abs]
        _ ≤ LatticeSumBounds.bigH C D.R.m D.R.f large₂.sc.b ^ C * C ^ (s * D.R.k * D.R.f) := by
          have a1 : Hb large₂.sc.b CX D.R.m D.R.f ^ CX ≤ LatticeSumBounds.bigH C D.R.m D.R.f large₂.sc.b ^ C := by
            unfold Hb LatticeSumBounds.bigH
            rw [← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith)]
            apply Real.rpow_le_rpow_of_exponent_le hb1
            have : CX * CX ≤ C * C := by
              rw [← abs_mul_abs_self CX]; nlinarith
            have hmf : 0 ≤ (D.R.m : ℝ) ^ 2 * D.R.f := by positivity
            nlinarith
          have a2 : |CX| ^ (s * D.R.k * D.R.f) * |cX| ^ (D.R.k * D.R.f) ≤ C ^ (s * D.R.k * D.R.f) := by
            have m1 : (1 : ℝ) ≤ max 1 |cX| := le_max_left _ _
            have b1 : |cX| ^ (D.R.k * D.R.f) ≤ (max 1 |cX|) ^ (s * D.R.k * D.R.f) := by
              calc |cX| ^ (D.R.k * D.R.f) ≤ (max 1 |cX|) ^ (D.R.k * D.R.f) := by
                    gcongr; exact le_max_right _ _
                _ ≤ (max 1 |cX|) ^ (s * D.R.k * D.R.f) := by
                    apply pow_le_pow_right₀ m1
                    rw [mul_assoc]
                    exact Nat.le_mul_of_pos_left _ (by omega)
            calc |CX| ^ (s * D.R.k * D.R.f) * |cX| ^ (D.R.k * D.R.f)
                ≤ |CX| ^ (s * D.R.k * D.R.f) * (max 1 |cX|) ^ (s * D.R.k * D.R.f) := by gcongr
              _ = (|CX| * max 1 |cX|) ^ (s * D.R.k * D.R.f) := (mul_pow _ _ _).symm
              _ ≤ C ^ (s * D.R.k * D.R.f) := by
                  have : 0 ≤ |CX| * max 1 |cX| := by positivity
                  gcongr
          have a3 : 0 ≤ |CX| ^ (s * D.R.k * D.R.f) * |cX| ^ (D.R.k * D.R.f) := by positivity
          have a4 : 0 ≤ LatticeSumBounds.bigH C D.R.m D.R.f large₂.sc.b ^ C := by
            unfold LatticeSumBounds.bigH; positivity
          exact mul_le_mul a1 a2 a3 a4
  · intro s hs
    have hk5 := D.R.m_add_three_le_k
    have hm2 := D.R.two_le_m
    have hn : ¬ (2 ≤ s ∧ s ≤ D.R.k - 2) := by omega
    have hy : s = D.R.k - 1 ∨ s = D.R.k := by omega
    have e : XiB D large₂ u C s = (C * D.R.k) ^ (D.R.k * D.R.f) *
        (LatticeSumBounds.bigH C D.R.m D.R.f large₂.sc.b ^ (C * (D.R.m : ℝ)) * NT D u) ^ (C * (D.R.k : ℝ)) := by
      unfold XiB XiS Xi
      rw [if_neg hn, if_pos hy]
      rfl
    rw [e]
    refine ⟨?_, le_refl _⟩
    have : 0 ≤ NT D u := by unfold NT; positivity
    have h2 : 0 ≤ LatticeSumBounds.bigH C D.R.m D.R.f large₂.sc.b ^ (C * (D.R.m : ℝ)) := by unfold LatticeSumBounds.bigH; positivity
    positivity
end Formalism.MainNotions.BridgeLemma
