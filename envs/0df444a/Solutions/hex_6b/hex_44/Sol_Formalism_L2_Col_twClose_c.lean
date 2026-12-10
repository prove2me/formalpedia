-- Prove2me | solution 1 for Formalism.L2.Col.twClose_c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T08:13:00.889495+00:00
-- url     : https://prove2.me/submissions/081f677a-b082-4b84-97b3-2569fd9c59a5

import Definitions.hex_01.hex_fb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TwChrOne
import Definitions.hex_04.hex_da.Def_Formalism_LocalToGlobal_Columns_ThetaOpenTwLevQ
import Definitions.hex_81.hex_f6.Def_Formalism_LocalToGlobal_Columns_ChainTwFin
import Definitions.hex_7a.hex_06.Def_Formalism_LocalToGlobal_Columns_UnfoldingNonvanishingDoubleCosetHolds
import Definitions.hex_7c.hex_3a.Def_Formalism_LocalToGlobal_Columns_RecLevelSymExt
import Definitions.hex_ec.hex_f9.Def_Formalism_LocalToGlobal_Columns_StabMapRLInjective
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Theorems.hex_48.hex_f9.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_add
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_e6.hex_18.Thm_Formalism_FG_InvIntVAux_Low_add
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_69.hex_29.Thm_Formalism_L2_Col_ciMem_sclLat
import Theorems.hex_e7.hex_f3.Thm_Formalism_L2_Col_qth_intAt_iff
import Theorems.hex_0f.hex_27.Thm_Formalism_L2_Col_qth_mulVec
import Theorems.hex_35.hex_18.Thm_Formalism_L2_Col_qth_vq_le
import Theorems.hex_86.hex_24.Thm_Formalism_L2_Ker_IntOff_add
import Theorems.hex_77.hex_1d.Thm_Formalism_L2_Ker_TorS_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_b6.hex_48.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_add
import Theorems.hex_28.hex_3b.Thm_Formalism_L2_Th1_E_AnaSys_Rd_add
import Theorems.hex_f2.hex_51.Thm_Formalism_L2_Th1_F_TaylorWp_T_add
import Theorems.hex_68.hex_8a.Thm_Formalism_LT_InvIntP_Low_add
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_5d.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_add
import Theorems.hex_18.hex_b8.Thm_TwChrOne
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add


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
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] (P : HeightOneSpectrum (𝓞 E))
namespace Formalism.L2.Col
theorem _root_.solution {m c : ℕ} (e : ℕ → ℤ) (he : ∀ l, 0 ≤ e l ∧ e l ≤ c) (hq0 : (qOf P : E) ≠ 0) (W : Sp E m ≃ₗ[E] Sp E m)
    (hW : ∀ i j, P.valuation E ((((toGLm E m W : GL (Fin m) E) : Matrix (Fin m) (Fin m) E) - 1) i j) ≤ P.valuation E (qOf P : E) ^ c)
    {x : Sp E m} (hx : x ∈ LocE.sclLat P (qOf P) m e) : W x ∈ LocE.sclLat P (qOf P) m e := by
  rw [ciMem_sclLat] at hx ⊢
  have hvq0 : P.valuation E (qOf P : E) ≠ 0 := (map_ne_zero _).2 hq0
  have hvq1 : P.valuation E (qOf P : E) ≤ 1 := qth_vq_le P (qOf P)
  have hpow : ∀ k : ℤ, 0 ≤ k → P.valuation E (qOf P : E) ^ k ≤ 1 := fun k hk => by
    rw [show k = ((k.toNat : ℕ) : ℤ) by omega, zpow_natCast]
    exact pow_le_one' hvq1 _
  have hxl : ∀ l : Fin m, P.valuation E (x l) ≤ P.valuation E (qOf P : E) ^ e l.1 := fun l => by
    have h1 := (qth_intAt_iff P _).1 (hx l)
    rw [map_mul, map_inv₀, map_zpow₀] at h1
    have h2 : P.valuation E (qOf P : E) ^ e l.1 ≠ 0 := zpow_ne_zero _ hvq0
    calc P.valuation E (x l) = P.valuation E (qOf P : E) ^ e l.1 * ((P.valuation E (qOf P : E) ^ e l.1)⁻¹ * P.valuation E (x l)) := by
          rw [← mul_assoc, mul_inv_cancel₀ h2, one_mul]
      _ ≤ P.valuation E (qOf P : E) ^ e l.1 * 1 := mul_le_mul' le_rfl h1
      _ = _ := mul_one _
  have hxl1 : ∀ l : Fin m, P.valuation E (x l) ≤ 1 := fun l => le_trans (hxl l) (hpow _ (he l.1).1)
  intro i
  rw [qth_mulVec, Pi.add_apply, mul_add]
  refine IntAt.add (hx i) ((qth_intAt_iff P _).2 ?_)
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Valuation.map_sum_le _ fun l _ => ?_
  rw [map_mul, map_mul, map_inv₀, map_zpow₀]
  have h3 : P.valuation E ((((toGLm E m W : GL (Fin m) E) : Matrix (Fin m) (Fin m) E) - 1) i l) * P.valuation E (x l) ≤
      P.valuation E (qOf P : E) ^ c := by
    calc _ ≤ P.valuation E (qOf P : E) ^ c * 1 := mul_le_mul' (hW i l) (hxl1 l)
      _ = _ := mul_one _
  calc (P.valuation E (qOf P : E) ^ e i.1)⁻¹ * (P.valuation E ((((toGLm E m W : GL (Fin m) E) : Matrix (Fin m) (Fin m) E) - 1) i l) *
        P.valuation E (x l)) ≤ (P.valuation E (qOf P : E) ^ e i.1)⁻¹ * P.valuation E (qOf P : E) ^ c := mul_le_mul' le_rfl h3
    _ = P.valuation E (qOf P : E) ^ ((c : ℤ) - e i.1) := by
      rw [zpow_sub₀ hvq0, zpow_natCast, div_eq_mul_inv, mul_comm]
    _ ≤ 1 := hpow _ (by have := (he i.1).2; omega)
end Formalism.L2.Col
