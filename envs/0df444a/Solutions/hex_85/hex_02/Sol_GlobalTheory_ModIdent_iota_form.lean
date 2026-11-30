-- Prove2me | solution 1 for GlobalTheory.ModIdent.iota_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:43:44.764144+00:00
-- url     : https://prove2.me/submissions/a129c65c-83b4-42f6-adc0-94214f00a274

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_60.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHermIsometryGraphModScalarFlagPairIota
import Theorems.hex_ec.hex_15.Thm_GlobalTheory_ModIdent_gsmul_mem
import Theorems.hex_16.hex_4b.Thm_GlobalTheory_ModIdent_mem_perp_lattice_flag_iff
import Theorems.hex_f4.hex_85.Thm_GlobalTheory_ModIdent_mem_iota
import Theorems.hex_94.hex_ea.Thm_GlobalTheory_ModIdent_integral_of_unimod
import Theorems.hex_62.hex_15.Thm_GlobalTheory_ModIdent_form_lift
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
omit [NumberField K]
namespace GlobalTheory.ModIdent
theorem _root_.solution {F F' : FlagD H r} {Λ : Submodule (𝓞 K) V} {g : ℕ} (hU : IsUnimod H Λ) {p q : V × V}
    (hp : p ∈ iotaGraph F F' Λ (g : 𝓞 K)) (hq : q ∈ iotaGraph F F' Λ (g : 𝓞 K)) :
    ∃ t : 𝓞 K, H.B p.1 q.1 - H.B p.2 q.2 = algebraMap (𝓞 K) K ((g : 𝓞 K) * t) := by
  obtain ⟨p1, p2, l, hl, m, hm, p3, p4⟩ := (mem_iota F F' Λ g p.1 p.2).1 hp
  obtain ⟨q1, q2, k, hk, n, hn, q3, q4⟩ := (mem_iota F F' Λ g q.1 q.2).1 hq
  rw [mem_perp_lattice_flag_iff] at p1 p2 q1 q2
  rw [form_lift F' F p1.1 q1.1 p3 q3, form_lift F F' p2.1 q2.1 p4 q4]
  obtain ⟨a, ha⟩ := integral_of_unimod hU hl hn
  obtain ⟨b, hb⟩ := integral_of_unimod hU hm (Λ.add_mem hk (gsmul_mem g hn))
  refine ⟨-a - b, ?_⟩
  rw [map_mul, map_natCast, map_sub, map_neg]
  change _ = (g : K) * (-(a : K) - (b : K))
  rw [ha, hb]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, LinearMap.map_smulₛₗ, map_natCast,
    smul_eq_mul]
  ring
end GlobalTheory.ModIdent
