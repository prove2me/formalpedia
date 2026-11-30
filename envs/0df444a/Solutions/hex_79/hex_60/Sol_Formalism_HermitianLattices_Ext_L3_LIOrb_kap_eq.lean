-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.L3.LIOrb.kap_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:21:28.472735+00:00
-- url     : https://prove2.me/submissions/636d95ab-f8dc-4ada-9ada-5260f23afb79

import Definitions.hex_02.hex_d0.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_MemSmulTopIff
import Definitions.hex_7e.hex_a7.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_LocalDensityRatioHolds
import Definitions.hex_b2.hex_ca.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SumOrbitsEquivariant
import Definitions.hex_b2.hex_2c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsLatticeOfFibLocNeZeroGood
import Definitions.hex_11.hex_71.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExtHomInjective
import Theorems.hex_93.hex_ba.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_nu_pos
import Theorems.hex_84.hex_8c.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_nu_mul_relIndex
import Theorems.hex_cc.hex_22.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_autExt_le
import Theorems.hex_53.hex_07.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_relIndex_fix_eq
import Theorems.hex_4b.hex_31.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_oM_ne_zero
import Theorems.hex_df.hex_3b.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_kap_alg
import Theorems.hex_24.hex_91.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_pair
import Theorems.hex_88.hex_b6.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_relIndex_autSub_ne_zero
import Theorems.hex_77.hex_4c.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_relIndex_cocycle
import Theorems.hex_39.hex_66.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_cut_locF
import Theorems.hex_17.hex_18.Thm_Formalism_HermitianLattices_Ext_L3_StabilizerLattices_isLattice_cut
import Theorems.hex_bd.hex_b9.Thm_Formalism_HermitianLattices_Ext_L3_U0_IsASD_cut
import Theorems.hex_6a.hex_d8.Thm_Formalism_HermitianLattices_Ext_L3_U0_IsLatIn_cut
import Theorems.hex_ca.hex_06.Thm_Formalism_HermitianLattices_Ext_L3_U0_IsSD_cut
import Theorems.hex_c8.hex_8f.Thm_Formalism_HermitianLattices_Ext_L3_UnimodularLocalization_isIntegralLat_cut
import Theorems.hex_50.hex_70.Thm_Formalism_HermitianLattices_Ext_L3_VecSplit_isSymm
import Theorems.hex_07.hex_c7.Thm_Formalism_HermitianLattices_Ext_L3_VecSplit_isTotPosDef
import Theorems.hex_85.hex_93.Thm_Formalism_HermitianLattices_Ext_L3_reductionMapsOfForms_absNorm_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Filter
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.LIOrb
variable {K F : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]
variable {V' : Type} [AddCommGroup V'] [Module K V'] [FiniteDimensional K V'] [Module (𝓞 K) V']
  [IsScalarTower (𝓞 K) K V']
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {h' : V' →ₗ⋆[K] V' →ₗ[K] K}
namespace Formalism.HermitianLattices.Ext.L3.LIOrb
theorem _root_.solution (hK : Formalism.HermitianLatticesTheory.IsCMUnram K) (hF : IsFixF K F) (hs : h.IsSymm) (hd : IsTotPosDef h)
    (S : VecSplit h h')
    {M₁ M₂ : Submodule (𝓞 K) V} (hM₁ : Submodule.IsLattice K M₁)
    (hM₁i : Formalism.HermitianLatticesTheory.IsIntegralLat h M₁) (hM₂ : Submodule.IsLattice K M₂)
    (hM₂i : Formalism.HermitianLatticesTheory.IsIntegralLat h M₂) {𝔭 : Ideal (𝓞 F)} (h𝔭 : 𝔭.IsMaximal) {n : 𝓞 F}
    (hn : n ≠ 0) (hx : h S.x₀ S.x₀ = algebraMap F K (n : F)) (hx₁ : S.x₀ ∈ locF 𝔭 M₁)
    (hx₂ : S.x₀ ∈ locF 𝔭 M₂) :
    ∀ᶠ J in atTop, ∀ᶠ k in atTop,
      kap S (locF 𝔭 M₁) 𝔭 n J k = kap S (locF 𝔭 M₂) 𝔭 n J k := by
  have hq : (0 : ℝ) < (Ideal.absNorm 𝔭 : ℝ) := by
    exact_mod_cast reductionMapsOfForms.absNorm_pos h𝔭
  have hT₁ := StabilizerLattices.isLattice_cut S hM₁
  have hT₂ := StabilizerLattices.isLattice_cut S hM₂
  have hT₁i := UnimodularLocalization.isIntegralLat_cut S hM₁i
  have hT₂i := UnimodularLocalization.isIntegralLat_cut S hM₂i

  set P := autExt S (locF 𝔭 M₁) with hP
  set W := autExt S (locF 𝔭 M₂) with hW
  set Q := autSub h' (S.cut (locF 𝔭 M₁)) with hQ
  set R := autSub h' (S.cut (locF 𝔭 M₂)) with hR
  have hPQ : P ≤ Q := autExt_le S _
  have hWR : W ≤ R := autExt_le S _
  have ho₁ : P.relIndex Q ≠ 0 := oM_ne_zero hs S hM₁ h𝔭 hx₁
  have ho₂ : W.relIndex R ≠ 0 := oM_ne_zero hs S hM₂ h𝔭 hx₂
  have hc : R.relIndex Q ≠ 0 := by
    rw [hR, hQ, LocalizedFibreSets.cut_locF, LocalizedFibreSets.cut_locF]
    exact relIndex_autSub_ne_zero h' hT₁ hT₂ h𝔭
  have hd' : Q.relIndex R ≠ 0 := by
    rw [hR, hQ, LocalizedFibreSets.cut_locF, LocalizedFibreSets.cut_locF]
    exact relIndex_autSub_ne_zero h' hT₂ hT₁ h𝔭
  have hu : W.relIndex Q ≠ 0 := Subgroup.relIndex_ne_zero_trans ho₂ hc
  have ht : Q.relIndex W ≠ 0 := fun h0 => hd' (Subgroup.relIndex_eq_zero_of_le_right hWR h0)
  have ha' : W.relIndex P ≠ 0 := fun h0 => hu (Subgroup.relIndex_eq_zero_of_le_right hPQ h0)
  have c1 := relIndex_cocycle P Q W ha' ho₁ ht
  have c2 := relIndex_cocycle Q R W hu hd' (by rw [Subgroup.relIndex_eq_one.mpr hWR]; exact one_ne_zero)
  rw [Subgroup.relIndex_eq_one.mpr hPQ, one_mul] at c1
  rw [Subgroup.relIndex_eq_one.mpr hWR, mul_one] at c2
  have h4 : W.relIndex P * P.relIndex Q * Q.relIndex R = R.relIndex Q * W.relIndex R * P.relIndex W := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ht)
    calc Q.relIndex W * (W.relIndex P * P.relIndex Q * Q.relIndex R)
        = (P.relIndex Q * Q.relIndex W * W.relIndex P) * Q.relIndex R := by ring
      _ = (Q.relIndex R * W.relIndex Q) * P.relIndex W := by rw [← c1]; ring
      _ = _ := by rw [← c2]; ring
  have h2 := nu_mul_relIndex hK hF hs hd hM₁ hM₁i hM₂ hM₂i h𝔭
  have h3 := nu_mul_relIndex hK hF (S.isSymm hs) (S.isTotPosDef hd) hT₁ hT₁i hT₂ hT₂i h𝔭
  rw [← LocalizedFibreSets.cut_locF, ← LocalizedFibreSets.cut_locF, ← hQ, ← hR] at h3
  filter_upwards [pair hK hF hs hd hM₁ hM₁i hM₂ hM₂i h𝔭 hn hx hx₁ hx₂] with J hJ
  filter_upwards [hJ] with k hk
  rw [relIndex_fix_eq hs, relIndex_fix_eq hs, ← hP, ← hW] at hk
  unfold kap oM
  rw [← hP, ← hW, ← hQ, ← hR]
  refine kap_alg (pow_pos hq _).ne' (pow_pos hq _).ne'
    (nu_pos hK hF hs hd hM₁ hM₁i h𝔭).ne' (nu_pos hK hF hs hd hM₂ hM₂i h𝔭).ne'
    (a := ((autSub h (locF 𝔭 M₂)).relIndex (autSub h (locF 𝔭 M₁)) : ℝ))
    (b := ((autSub h (locF 𝔭 M₁)).relIndex (autSub h (locF 𝔭 M₂)) : ℝ))
    (c := (R.relIndex Q : ℝ)) (d := (Q.relIndex R : ℝ)) (a' := (W.relIndex P : ℝ))
    (b' := (P.relIndex W : ℝ)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ h2 h3 ?_
  · exact_mod_cast relIndex_autSub_ne_zero h hM₁ hM₂ h𝔭
  · exact_mod_cast relIndex_autSub_ne_zero h hM₂ hM₁ h𝔭
  · exact_mod_cast hd'
  · exact_mod_cast ha'
  · exact_mod_cast ho₁
  · exact_mod_cast ho₂
  · exact_mod_cast hk
  · exact_mod_cast h4
end Formalism.HermitianLattices.Ext.L3.LIOrb
