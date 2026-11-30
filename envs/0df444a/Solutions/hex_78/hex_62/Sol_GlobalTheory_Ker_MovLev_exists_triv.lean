-- Prove2me | solution 1 for GlobalTheory.Ker.MovLev.exists_triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:15:13.012583+00:00
-- url     : https://prove2.me/submissions/d1be2156-0ad1-43ef-ad1f-be5150ea617e

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_4c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeRationalVectorsInAdelicTranslate
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalUnitaryGroupStructure
import Definitions.hex_71.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FiniteAdelicLatticeTransportLaws
import Definitions.hex_f2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCommonSmulMem
import Definitions.hex_da.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualLatticesAtLevel
import Theorems.hex_6c.hex_e6.Thm_GlobalTheory_Ker_MovLev_idem_mem
import Theorems.hex_16.hex_a7.Thm_GlobalTheory_Ker_MovLev_trivAt_fmt
import Theorems.hex_5a.hex_76.Thm_GlobalTheory_Ker_MovLev_trivOff_fmt
import Theorems.hex_48.hex_eb.Thm_GlobalTheory_Ker_MovLev_mov_left
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_78.hex_8e.Thm_GlobalTheory_Ker_Grp_rational_points_and_parts
import Theorems.hex_c6.hex_0f.Thm_GlobalTheory_SW_Lev_bar_bar
import Theorems.hex_a0.hex_97.Thm_GlobalTheory_SW_Lev_mem_conjI


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.MovLev
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Member (cF)
open GlobalTheory.AdLat (hermA sg latOf)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {k : ℕ}
variable {S T : HSp D}
namespace GlobalTheory.Ker.MovLev
theorem _root_.solution (C : Ctx S T) (Lv : SW.Level C.X) {g : GA D T} {L : Lt D.host.E T.rank}
    (hm : IsMov (fmt T g) C.X.Λ L) (hL : L ∈ Lv.lats) :
    ∃ g' ∈ GfC T, TrivAt T (C.under Lv) g' ∧ IsMov (fmt T g') C.X.Λ L := by
  obtain ⟨-, hmul, hsplit, hinf, hlev⟩ := (GlobalTheory.Ker.Grp.rational_points_and_parts D S T C).2.2.2 T
  obtain ⟨a, ha, f, hf, rfl⟩ := hsplit g
  obtain ⟨f₁, hf₁, f₂, -, rfl, -, t₁, t₂⟩ := hlev (C.under Lv) (Ideal.under_ne_bot _ Lv.ne_bot) f hf
  rw [(hmul _ _).2.1, (hinf a ha).1, one_mul, (hmul _ _).2.1] at hm
  obtain ⟨-, s, hs, h1, h2⟩ := hL
  obtain ⟨t, ht⟩ := (IsCMField.ringOfIntegersComplexConj_eq_self_iff D.host.E (Lev.bar s * s)).1 (by
    change Lev.bar _ = _
    rw [map_mul, Lev.bar_bar, mul_comm])
  have ht' : algebraMap (𝓞 D.host.F) (𝓞 D.host.E) t = Lev.bar s * s := ht
  have hc : IsCoprime (Ideal.span {Lev.bar s * s}) Lv.𝔪 := by
    refine Lev.cop_mul ?_ hs.of_mul_right_left
    obtain ⟨b, m, hm', e⟩ := Lev.cop_iff.1 hs.of_mul_right_right
    exact Lev.cop_iff.2 ⟨Lev.bar b, Lev.bar m, Lev.mem_conjI.1 hm', by rw [← map_mul, ← map_add, e, map_one]⟩
  have hv : ∀ v : HeightOneSpectrum (𝓞 D.host.F), C.under Lv ≤ v.asIdeal → t ∉ v.asIdeal := fun v hv htv => by
    haveI := v.isPrime
    obtain ⟨Q, hQ, hQp, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral v.asIdeal Lv.𝔪 hv
    obtain ⟨b, m, hm', e'⟩ := Lev.cop_iff.1 hc
    rw [← e, Ideal.mem_comap, ht'] at htv
    exact hQp.ne_top ((Ideal.eq_top_iff_one _).2 (e' ▸ add_mem (Ideal.mul_mem_left _ _ htv) (hQ hm')))
  refine ⟨f₁, hf₁, t₁, mov_left hm (trivAt_fmt t₁) (trivOff_fmt t₂) (fun z hz => idem_mem _ hv (fun v hv => ?_) hz)
    fun z hz => idem_mem _ hv (fun v hv => ?_) hz⟩
  · rw [ht', mul_smul]; exact C.X.Λ.smul_mem _ (h1 v hv)
  · rw [ht', mul_smul]; exact L.smul_mem _ (h2 v hv)
end GlobalTheory.Ker.MovLev
