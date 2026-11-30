-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.L3.PinF.exists_exact_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:35:11.873054+00:00
-- url     : https://prove2.me/submissions/f6087b00-5dac-4965-8e1f-7a796e0c0bcf

import Definitions.hex_25.hex_97.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsLatticeVdLeOne
import Definitions.hex_a5.hex_32.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_LocalDensitySeventh
import Definitions.hex_56.hex_3a.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_LocalDensitySixth
import Definitions.hex_b5.hex_62.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_InvMemLocROfUnimod
import Definitions.hex_d6.hex_5e.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsExactLift
import Theorems.hex_e6.hex_aa.Thm_Formalism_HermitianLattices_Ext_L3_PinF_exists_norm_int
import Theorems.hex_f0.hex_36.Thm_Formalism_HermitianLattices_Ext_L3_PinF_newton_iter
import Theorems.hex_56.hex_36.Thm_Formalism_HermitianLattices_Ext_L3_Cell_congrP_iff_inI
import Theorems.hex_34.hex_c8.Thm_Formalism_HermitianLattices_Ext_L3_Cell_exists_near
import Theorems.hex_bb.hex_85.Thm_Formalism_HermitianLattices_Ext_L3_LocF_le_locF
import Theorems.hex_b2.hex_a0.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_le_locF
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_6d.hex_35.Thm_Formalism_HermitianLattices_Ext_L3_WCA_inL_zero_iff
import Theorems.hex_07.hex_69.Thm_P2M_Formalism_HermitianLattices_Ext_L3_Cell_inI___dc4ac2cc5e49


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.PinF
open idealPowerSpanBounds
variable {K F : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]
local notation "ι" => algebraMap (𝓞 F) (𝓞 K)
namespace Formalism.HermitianLattices.Ext.L3.PinF
theorem _root_.solution (hK : Formalism.HermitianLatticesTheory.IsCMUnram K) (hF : IsFixF K F)
    {h : V →ₗ⋆[K] V →ₗ[K] K} (hs : h.IsSymm) (hd : IsTotPosDef h) {L : Submodule (𝓞 K) V}
    (hL : Submodule.IsLattice K L) (hLi : Formalism.HermitianLatticesTheory.IsIntegralLat h L) {𝔭 : Ideal (𝓞 F)}
    (h𝔭 : 𝔭.IsMaximal) {x₀ : V} (h1 : h x₀ x₀ = 1) {k : ℕ} (hk : 1 ≤ k) {y : V} (hy : y ∈ L)
    (hyy : CongrP 𝔭 k (h y y) 1) :
    ∃ z ∈ locF 𝔭 L, h z z = 1 ∧ z - y ∈ (extP K 𝔭 ^ k • locF 𝔭 L : Submodule (𝓞 K) V) := by
  haveI := h𝔭.isPrime
  obtain ⟨a, ha⟩ := exists_norm_int hF hs hLi hy
  have hI0 : WCA.InI 𝔭 k (algebraMap (𝓞 K) K (ι (a - 1))) := by
    have := Cell.congrP_iff_inI.1 hyy
    rwa [ha, ← map_one (algebraMap (𝓞 K) K), ← map_sub, ← map_one (algebraMap (𝓞 F) (𝓞 K)),
      ← map_sub] at this
  have ha1 : a - 1 ∈ 𝔭 ^ k := (Cell.inI_ι h𝔭).1 hI0
  obtain ⟨v, hv⟩ := Cell.exists_near h𝔭 hF hs hL hLi (n := 1) one_ne_zero
    ⟨x₀, by rw [h1, map_one, map_one]⟩
  obtain ⟨y', hy', a', ha', ha1', hd'⟩ := newton_iter hK hF h𝔭 hk hy ha ha1 v
  have hI : WCA.InI 𝔭 (v + k) (h y' y' - algebraMap (𝓞 K) K (ι 1)) := by
    rw [ha', ← map_sub, ← map_sub]
    exact (Cell.inI_ι h𝔭).2 (by rw [add_comm]; exact ha1')
  obtain ⟨z, hz0, hz1, hzd⟩ :=
    hv k hk y' ((WCA.inL_zero_iff h𝔭.isPrime).2 (localizedQuotients.le_locF 𝔭 L hy')) hI
  refine ⟨z, (WCA.inL_zero_iff h𝔭.isPrime).1 hz0, by rw [hz1, map_one, map_one], ?_⟩
  have : z - y = (z - y') + (y' - y) := by abel
  rw [this]
  exact Submodule.add_mem _ (WCA.InL.mem h𝔭.isPrime hzd)
    (Submodule.smul_mono le_rfl (localizedQuotients.le_locF 𝔭 L) hd')
end Formalism.HermitianLattices.Ext.L3.PinF
