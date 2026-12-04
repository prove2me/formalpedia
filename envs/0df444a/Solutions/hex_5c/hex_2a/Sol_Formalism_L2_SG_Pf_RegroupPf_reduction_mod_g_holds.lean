-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RegroupPf.reduction_mod_g_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:12:34.917326+00:00
-- url     : https://prove2.me/submissions/ef3825b7-65d6-40a1-a939-3788486b7e8d

import Definitions.hex_a2.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfTermCar
import Definitions.hex_03.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfModGOfAt
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a5.hex_ad.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_add
import Theorems.hex_ba.hex_75.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_smul
import Theorems.hex_75.hex_50.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_zero
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_38.hex_65.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_add
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_6d.hex_bc.Thm_P2M_Formalism_L2_SG_NormCut_crd_smul__43e598ed7e8d
import Theorems.hex_3e.hex_ad.Thm_P2M_Formalism_L2_SG_NormCut_incl_smul__5d377137496d
import Theorems.hex_ad.hex_3b.Thm_P2M_Formalism_L2_SG_Pf_Vanish2_incl_smul__15d10febf6c6
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RegroupPf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.RegroupPf
theorem _root_.solution : ModGOfAtC := by
  intro D X g1 Λ hΛ v hv
  obtain ⟨c, hcop, hcv⟩ := hv
  have hg0 : X.B.g ≠ 0 := by
    rw [X.g_eq]; exact Nat.mul_ne_zero (D.host.g_prime 0).ne_zero (D.host.g_prime 1).ne_zero
  have hgE : (X.B.g : X.B.I.E) ≠ 0 := Nat.cast_ne_zero.mpr hg0
  set q : X.B.I.E := ((X.B.g : X.B.I.E))⁻¹ with hqdef
  set ι : X.B.I.E →+* X.B.I.E ⊗[X.B.I.F] Af X.B.I.F := Formalism.UG.inclE (F := X.B.I.F) (E := X.B.I.E) (Af X.B.I.F) with hι
  have hq : ι q * (X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) = 1 := by
    rw [← map_natCast ι, ← map_mul, hqdef, inv_mul_cancel₀ hgE, map_one]
  have key : ∀ z ∈ mL X.B.I X.B.g, ι q • z ∈ X.B.I.Lf := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨x, hx, rfl⟩ := hx
      rw [smul_smul, hq, one_smul]; exact hx
    | zero => rw [smul_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
    | smul t a _ ha => rw [smul_comm]; exact Submodule.smul_mem _ t ha
  set w : (VS D).V := (X.ιE (q * c)) • v with hwdef
  have hwΛ : w ∈ Λ := by
    rw [hΛ, hwdef, Formalism.L2.SG.NormCut.crd_smul' X, Formalism.L2.SG.NormCut.incl_smul' X, mulVec_smul,
      RingEquiv.symm_apply_apply, map_mul, map_natCast, mul_smul]
    exact key _ hcv
  intro P hgP
  have hcP : ((c : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal := by
    intro hc
    have h1 : IsCoprime ((c : ℤ)) ((X.B.g : ℤ)) := Nat.isCoprime_iff_coprime.mpr hcop
    obtain ⟨a, b, hab⟩ := h1.map (Int.castRingHom (𝓞 D.host.E))
    have hg' : (((X.B.g : ℕ) : ℤ) : 𝓞 D.host.E) ∈ P.asIdeal := by
      rw [Int.cast_natCast, X.g_eq]; exact hgP
    have hc' : (((c : ℕ) : ℤ) : 𝓞 D.host.E) ∈ P.asIdeal := by rw [Int.cast_natCast]; exact hc
    have h1P : (1 : 𝓞 D.host.E) ∈ P.asIdeal := by
      rw [← hab]
      exact P.asIdeal.add_mem (P.asIdeal.mul_mem_left _ hc') (P.asIdeal.mul_mem_left _ hg')
    exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1P)
  have hcv' : ((c : ℕ) : 𝓞 D.host.E) • v = ((gS D : ℕ) : 𝓞 D.host.E) • w := by
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, hwdef, ← Nat.cast_smul_eq_nsmul D.host.E,
      ← Nat.cast_smul_eq_nsmul D.host.E, smul_smul]
    congr 1
    rw [← map_natCast X.ιE (gS D), ← map_mul, ← mul_assoc, hqdef, show gS D = X.B.g from X.g_eq.symm,
      mul_inv_cancel₀ hgE, one_mul, map_natCast]
  exact ⟨_, hcP, by rw [hcv']; exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) hwΛ⟩
end Formalism.L2.SG.Pf.RegroupPf
