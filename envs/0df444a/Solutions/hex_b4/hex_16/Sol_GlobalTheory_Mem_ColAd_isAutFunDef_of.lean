-- Prove2me | solution 1 for GlobalTheory.Mem.ColAd.isAutFunDef_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T20:46:53.232677+00:00
-- url     : https://prove2.me/submissions/3fb4cd51-17d3-459d-9357-37ac9ce8dbc0

import Mathlib
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_32.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulAntiOfUnitary
import Definitions.hex_0c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComplexFormsFiniteDimensional
import Definitions.hex_90.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDiamondPreservesComplexForms
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_2c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyCongOne
import Theorems.hex_e4.hex_ad.Thm_GlobalTheory_Mem_ColAd_lT_mul
import Theorems.hex_e6.hex_1b.Thm_GlobalTheory_Mem_ColAd_lT_mem
import Theorems.hex_92.hex_ee.Thm_GlobalTheory_Mem_ColAd_continuous_lT
import Theorems.hex_20.hex_d8.Thm_GlobalTheory_Mem_ColAd_infN_of_fin
import Theorems.hex_0a.hex_58.Thm_GlobalTheory_Mem_ColAd_continuous_infN
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_3b.hex_13.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_topGroupHA
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.TopStep Matrix
open Formalism.L2.Theta Formalism.MainNotions.StandardLattice GlobalTheory.Mem.Th Filter Topology
open Formalism.IndefR.Lev (finE swapAE EAf)
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ColAd
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (θ : InfF D) (V : HSp D) {n : ℕ} (hn : V.rank = n) {ι : Type} (t : ι ≃ D.what₂.Tau)
variable {V}
namespace GlobalTheory.Mem.ColAd
theorem _root_.solution [Fintype ι] (hθ : IsInfFam θ) (G : ι → Matrix (Fin n) (Fin n) ℂ) (lam : ι → DomWeight n)
    [FiniteDimensional ℂ (ValC G lam)] (Φ : GA D V → Frames G → ℂ) (h1 : ∀ g, Φ g ∈ ValC G lam)
    (h2 : ∀ γ ∈ GQ V, ∀ g, lT G (infN θ V hn t γ) (Φ (γ * g)) = Φ g) (h3 : ∀ᶠ κ in 𝓝 (1 : GA D V), ∀ g, Φ (g * κ) = Φ g)
    (h4 : ∀ k ∈ GinfC V, ∀ g, Φ (g * k) = Φ g) (l : (Frames G → ℂ) →ₗ[ℂ] ℂ) :
    IsAutFunDef V fun g => l (lT G (infN θ V hn t g) (Φ g)) := by
  haveI : IsTopologicalGroup (GA D V) := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.topGroupHA _ _
  refine ⟨⟨fun γ hγ g => by rw [map_mul, lT_mul, h2 γ hγ], ?_, continuous_iff_continuousAt.2 fun g₀ => ?_⟩, ?_⟩
  · let U : Subgroup (GA D V) :=
      { carrier := {κ | ∀ g, Φ (g * κ) = Φ g}
        one_mem' := fun g => by rw [mul_one]
        mul_mem' := fun {a b} ha hb g => by rw [← mul_assoc, hb, ha]
        inv_mem' := fun {a} ha g => by rw [← ha, inv_mul_cancel_right] }
    exact ⟨U, Subgroup.isOpen_of_mem_nhds U (g := 1) h3, fun k hk hk' g => by
      rw [map_mul, infN_of_fin θ hn t hk', mul_one, hk g]⟩
  · refine (continuous_lT G lam l (h1 g₀) (continuous_infN θ hn t hθ)).continuousAt.congr ?_
    have ht : Tendsto (fun g : GA D V => g₀⁻¹ * g) (𝓝 g₀) (𝓝 1) := by
      have := (continuous_const_mul g₀⁻¹).tendsto g₀
      rwa [inv_mul_cancel] at this
    filter_upwards [ht.eventually h3] with g hg
    rw [← hg g₀, mul_inv_cancel_left]
  · let Ψ : Module.Dual ℂ (ValC G lam) →ₗ[ℂ] (GA D V → ℂ) :=
      LinearMap.pi fun g => Module.Dual.eval ℂ _ ⟨_, lT_mem G lam (infN θ V hn t g) (h1 g)⟩
    refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range Ψ) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, hk, rfl⟩
    refine ⟨l ∘ₗ lT G (infN θ V hn t k) ∘ₗ (ValC G lam).subtype, funext fun g => ?_⟩
    show l (lT G (infN θ V hn t k) (lT G (infN θ V hn t g) (Φ g))) = l (lT G (infN θ V hn t (g * k)) (Φ (g * k)))
    rw [map_mul, lT_mul, h4 k hk]
end GlobalTheory.Mem.ColAd
