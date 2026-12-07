-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.PKLt1.pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:31:03.299539+00:00
-- url     : https://prove2.me/submissions/34fb8157-7896-44a5-9950-3b20ef5b2a55

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_a9.hex_5e.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_UnipotentZeroOfLevel
import Theorems.hex_9a.hex_bb.Thm_PositivityTheory_AdelicQuotientData_PKLt1_pw_eq
import Theorems.hex_83.hex_44.Thm_PositivityTheory_AdelicQuotientData_PKLt1_pos_wh
import Theorems.hex_cf.hex_72.Thm_PositivityTheory_AdelicQuotientData_PKLt1_pos_unit
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.PKLt1
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {m k : ℕ}
namespace PositivityTheory.AdelicQuotientData.PKLt1
theorem _root_.solution (hG0 : jumpWindows.G0) (hP2 : P2) (hD0 : D0) (hC0 : C0) (hK5e : CornerEmbedding) (hK5a : TransformsEmbedding) (hk : 1 ≤ k) (hkm : k < m)
    {ψ : AddChar (Ad E) ℂ} (hψ : StdPsi ψ) {S : Finset (Pl E)} {ι : GA E k →* GA E m} (hι : IsEmb ι) {u : ℝ}
    {φ' : XB E k} {U' : Set (GA E k)}
    (hU'p : ∀ c ∈ U', 1 / 2 ≤ Dt c ∧ Dt c ≤ 2 ∧ 0 < (conj (Wh ψ φ' c) * (Dt c : ℂ) ^ ((u : ℂ) * Complex.I)).re)
    {U : Set (GA E m)} (hUU : ∀ g, ι g ∈ U → g ∈ U') {φ : XB E m} (hφ : Good ψ (m - 1) (φ : GA E m → ℂ))
    (hb : ∃ C, C ⊆ U ∧ (∀ c ∈ C, GlobalTheory k c) ∧ Bump ψ S (fun g => InS S g ∧ Mir k g) C (Wh ψ φ))
    (hφ' : Good ψ (k - 1) (φ' : GA E k → ℂ)) (hsph : SphOff S (PW ψ (fun g => pT ψ k (m - k) φ (ι g)) φ')) :
    ∃ a b : ℝ, 0 < a ∧ ∀ g ∈ G0 S, PW ψ (fun g => pT ψ k (m - k) φ (ι g)) φ' g ≠ 0 →
      a ≤ Dt g ∧ Dt g ≤ b ∧
        0 ≤ (PW ψ (fun g => pT ψ k (m - k) φ (ι g)) φ' g * (Dt g : ℂ) ^ ((u : ℂ) * Complex.I)).re := by
  obtain ⟨C, hCU, hCblk, -, -, -, hB⟩ := hb
  obtain ⟨hex, hK⟩ := hK5e E m k hkm.le
  obtain ⟨-, hblk, hsurj, -, -, -, -, hloc, -, huu, hpsn⟩ := hK ι hι
  obtain ⟨-, hmul, -, -, hDuu, -, -, -, -, -, hDint⟩ := hD0 E k
  obtain ⟨-, hmulm, -, -, hDuum, -⟩ := hD0 E m
  have hm1 : 1 ≤ m := by omega
  refine ⟨1 / 2, 2, by norm_num, fun g hg hpw => ?_⟩
  obtain ⟨n, g₀, κ, hn, hg₀, hκi, hκS, hκw, rfl⟩ := (hC0 E k S).2.2.2.1 g hg
  have e1 : PW ψ (fun g => pT ψ k (m - k) φ (ι g)) φ' (n * g₀ * κ) =
      Wh ψ φ (ι g₀) * conj (Wh ψ φ' g₀) := by
    rw [hsph _ κ hκi hκS hκw, pw_eq hK5a hk hkm hψ hι hφ, map_mul, pos_wh hP2 hm1 hψ hφ ((huu n).2 hn),
      pos_wh hP2 hk hψ hφ' hn, hpsn]
    have hc : conj (psN ψ n * Wh ψ φ' g₀) = conj (psN ψ n) * conj (Wh ψ φ' g₀) := map_mul _ _ _
    rw [hc]
    linear_combination (Wh ψ φ (ι g₀) * conj (Wh ψ φ' g₀)) * pos_unit hP2 hψ n
  have hDg : Dt (n * g₀ * κ) = Dt g₀ := by
    rw [hmul, hmul, hDuu 0 n hn, hDint κ hκi hκw]; ring
  rw [e1] at hpw ⊢
  rw [hDg]
  have hIn : InS S (ι g₀) := fun w hw => by
    obtain ⟨ιw, hιw⟩ := hex (w.adicCompletion E)
    rw [(hloc w ιw hιw).2.1 g₀, hg₀ w hw, map_one]
  have hMir : Mir k (ι g₀) := fun i c h => hblk g₀ i c (h.imp id fun h => h.le)
  obtain ⟨n', c, hcC, t, hn', -, hgc, ht, hWt⟩ := hB (ι g₀) ⟨hIn, hMir⟩ (left_ne_zero_of_mul hpw)
  obtain ⟨c₀, rfl⟩ := hsurj c (hCblk c hcC)
  have hc₀ : c₀ ∈ U' := hUU c₀ (hCU hcC)
  obtain ⟨n₀, hn₀d⟩ : ∃ n₀, n₀ = g₀ * c₀⁻¹ := ⟨_, rfl⟩
  have hιn : ι n₀ = n' := by rw [hn₀d, map_mul, map_inv, hgc, mul_inv_cancel_right]
  have hn₀ : UU 0 n₀ := (huu n₀).1 (hιn ▸ hn')
  have hg₀eq : g₀ = n₀ * c₀ := by rw [hn₀d, inv_mul_cancel_right]
  have hDt : Dt g₀ = Dt c₀ := by rw [hg₀eq, hmul, hDuu 0 n₀ hn₀, one_mul]
  obtain ⟨hlo, hhi, hre⟩ := hU'p c₀ hc₀
  refine ⟨hDt ▸ hlo, hDt ▸ hhi, ?_⟩
  have hval : Wh ψ φ (ι g₀) * conj (Wh ψ φ' g₀) = (t : ℂ) * conj (Wh ψ φ' c₀) := by
    rw [hWt, ← hιn, hpsn, hg₀eq, pos_wh hP2 hk hψ hφ' hn₀]
    have hc : conj (psN ψ n₀ * Wh ψ φ' c₀) = conj (psN ψ n₀) * conj (Wh ψ φ' c₀) := map_mul _ _ _
    rw [hc]
    linear_combination ((t : ℂ) * conj (Wh ψ φ' c₀)) * pos_unit hP2 hψ n₀
  rw [hval, hDt, mul_assoc, Complex.re_ofReal_mul]
  exact mul_nonneg ht hre.le
end PositivityTheory.AdelicQuotientData.PKLt1
