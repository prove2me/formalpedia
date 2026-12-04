-- Prove2me | solution 1 for GlobalTheory.ClassRegroup.sum_regroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:29:48.534071+00:00
-- url     : https://prove2.me/submissions/8c03a289-715f-45fa-9580-53384cff3466

import Mathlib
import Definitions.hex_58.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ClassSumIntegral
import Definitions.hex_97.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GamOrdNeZero
import Definitions.hex_ff.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryGroupAdelicClassesViaFiniteAdelicPart
import Definitions.hex_81.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralEqVolMulSum
import Theorems.hex_7b.hex_9b.Thm_GlobalTheory_ClassRegroup_integral_eq_vol_mul_sum
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory Formalism.L2.Theta
open Formalism.IndefR
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ClassRegroup
namespace GlobalTheory.ClassRegroup
theorem _root_.solution {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
    [BorelSpace G] [Group H] (ν : Measure G) [ν.IsMulLeftInvariant] (π : G →* H) (Γ : Subgroup G) [Countable Γ] {𝓖 : Set G}
    (h𝓖 : IsFundamentalDomain Γ 𝓖 ν) {J J'' : Subgroup H} (hle : J'' ≤ J) (ho : IsOpen (J.comap π : Set G))
    (ho'' : IsOpen (J''.comap π : Set G)) (h1 : ν (J.comap π) = 1) (h0 : ν (J''.comap π) ≠ 0)
    {I : Type} [Fintype I] (y : I → H) (hy : Bridge.IsReps (π.comp Γ.subtype) J y) (a : I → G) (ha : ∀ i, π (a i) = y i)
    {I'' : Type} [Fintype I''] (y'' : I'' → H) (hy'' : Bridge.IsReps (π.comp Γ.subtype) J'' y'') (a'' : I'' → G)
    (ha'' : ∀ i, π (a'' i) = y'' i)
    (Φ : G → ℂ) (hl : ∀ γ ∈ Γ, ∀ h, Φ (γ * h) = Φ h) (hr : ∀ k ∈ J.comap π, ∀ h, Φ (h * k) = Φ h) :
    ∑ i, ((ν (J''.comap π)).toReal : ℂ) * ((Nat.card (Bridge.stab (π.comp Γ.subtype) J'' (y'' i)) : ℂ))⁻¹ * Φ (a'' i) =
      ∑ i, ((Nat.card (Bridge.stab (π.comp Γ.subtype) J (y i)) : ℂ))⁻¹ * Φ (a i) := by
  have hle' : J''.comap π ≤ J.comap π := Subgroup.comap_mono hle
  have htop : ν (J''.comap π) ≠ ⊤ := ne_top_of_le_ne_top (h1 ▸ ENNReal.one_ne_top) (measure_mono (μ := ν) (show (J''.comap π : Set G) ⊆ J.comap π from hle'))
  have e1 := (integral_eq_vol_mul_sum ν π Γ h𝓖 J ho (by rw [h1]; exact one_ne_zero) (by rw [h1]; exact ENNReal.one_ne_top)
    y hy a ha Φ hl hr).2.2
  have e2 := (integral_eq_vol_mul_sum ν π Γ h𝓖 J'' ho'' h0 htop y'' hy'' a'' ha'' Φ hl (fun k hk => hr k (hle' hk))).2.2
  rw [h1, ENNReal.toReal_one, Complex.ofReal_one, one_mul] at e1
  rw [← e1, e2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
end GlobalTheory.ClassRegroup
