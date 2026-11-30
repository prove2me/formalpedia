-- Prove2me | solution 1 for GlobalTheory.Dict.UWLat.isMark_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:46:10.413136+00:00
-- url     : https://prove2.me/submissions/8bd891b1-92b6-45a4-8e84-44a359431ca8

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_cf.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LatticeSpanMembership
import Definitions.hex_03.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CmTypeLetterFrameColumnDictionary
import Definitions.hex_5e.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermFormConjDiag
import Definitions.hex_61.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ContinuousRmulPair
import Definitions.hex_8d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UniformisationComponentLatticesMarkings
import Theorems.hex_34.hex_6b.Thm_GlobalTheory_Dict_UWLat_nsmul_cancel
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.UWLat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.Dict.UWLat
theorem _root_.solution {H : Host E} (Dw D : Datum H) (l : Geo.Tor.Level H) (L : Lt E r)
    (f : D.La →ₗ[𝓞 E] (Fin r → E)) (hinj : Function.Injective f) (hf : ∀ v, v ∈ L ↔ ∃ a, f a = v)
    (t : Dw.La →ₗ[𝓞 E] D.La) (ht : ∀ a, (∃ b, t a = l.M' • b) ↔ ∃ b, a = l.M' • b)
    (hs : ∀ b, ∃ a e, b = t a + l.M' • e) : IsMark l L (f ∘ₗ t) := by
  obtain ⟨m, hm⟩ : l.M ∣ l.M' := Nat.dvd_lcm_left _ _
  have hm0 : m ≠ 0 := by
    rintro rfl
    have h3 := l.three_le
    exact Nat.lcm_ne_zero (by omega) l.A_pos.ne' (hm.trans (mul_zero _))
  refine ⟨fun a => (hf _).2 ⟨_, rfl⟩, fun a _ ⟨u, hu, hau⟩ => ?_, fun v hv => ?_⟩
  · obtain ⟨b, rfl⟩ := (hf u).1 hu
    have h1 : t a = l.M • b := hinj (by rw [map_nsmul]; exact hau)
    obtain ⟨b', hb'⟩ := (ht (m • a)).1 ⟨b, by rw [map_nsmul, h1, hm, mul_comm, mul_smul]⟩
    exact ⟨b', nsmul_cancel Dw hm0 (by rw [hb', hm, mul_comm, mul_smul])⟩
  · refine Submodule.smul_induction_on hv (fun s hs' w hw => ?_) ?_
    · obtain ⟨b, rfl⟩ := (hf w).1 hw
      obtain ⟨a, e, rfl⟩ := hs b
      refine ⟨s • a, Submodule.smul_mem_smul hs' Submodule.mem_top, f (s • m • e), (hf _).2 ⟨_, rfl⟩, ?_⟩
      rw [LinearMap.comp_apply, ← map_nsmul, ← map_add, ← map_smul, map_smul t, smul_add, hm, mul_smul,
        smul_comm s l.M]
    · rintro x y ⟨a, ha, u, hu, rfl⟩ ⟨a', ha', u', hu', rfl⟩
      refine ⟨a + a', add_mem ha ha', u + u', add_mem hu hu', ?_⟩
      rw [map_add, smul_add]; abel
end GlobalTheory.Dict.UWLat
