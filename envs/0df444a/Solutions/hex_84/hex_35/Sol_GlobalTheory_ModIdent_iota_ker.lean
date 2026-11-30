-- Prove2me | solution 1 for GlobalTheory.ModIdent.iota_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:43:48.145904+00:00
-- url     : https://prove2.me/submissions/ce9a8a4a-ac2b-4a3e-96b5-7e4f1a023e6a

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_60.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHermIsometryGraphModScalarFlagPairIota
import Theorems.hex_a5.hex_b0.Thm_GlobalTheory_ModIdent_mem_smulLat
import Theorems.hex_16.hex_4b.Thm_GlobalTheory_ModIdent_mem_perp_lattice_flag_iff
import Theorems.hex_f4.hex_85.Thm_GlobalTheory_ModIdent_mem_iota
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.ModIdent
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {H : HermSpace K V} {r : ℕ}
namespace GlobalTheory.ModIdent
theorem _root_.solution {F F' : FlagD H r} {Λ : Submodule (𝓞 K) V} {g : ℕ} (hg : 1 ≤ g)
    (h : IsAdm F F' Λ (g : 𝓞 K)) {y : V} (hy : ((0 : V), y) ∈ iotaGraph F F' Λ (g : 𝓞 K)) :
    y ∈ smulLat (g : 𝓞 K) (flagPairDefinitePartLattice F F' Λ) := by
  have hg0 : (g : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [mem_iota] at hy
  obtain ⟨-, h2, l', hl', m, hm, h3, h4⟩ := hy
  obtain ⟨x, -, hx, hxg⟩ := h (Fin.last r) 0 l' hl' (by simpa [FlagD.X] using h3)
  obtain ⟨n, hn, hxn⟩ := (mem_smulLat g Λ _).1 hxg
  have hx' : x ∈ F.X := by simpa [FlagD.X] using hx
  rw [mem_smulLat]
  refine ⟨(g : K)⁻¹ • y, ?_, by rw [smul_smul, mul_inv_cancel₀ hg0, one_smul]⟩
  rw [mem_perp_lattice_flag_iff] at h2 ⊢
  refine ⟨fun v hv => by simp [h2.1 v hv], m - n, Λ.sub_mem hm hn, ?_⟩
  rw [← F.X.smul_mem_iff hg0, smul_sub, smul_smul, mul_inv_cancel₀ hg0, one_smul, smul_sub, ← hxn]
  have := F.X.add_mem h4 hx'
  convert this using 1; abel
end GlobalTheory.ModIdent
