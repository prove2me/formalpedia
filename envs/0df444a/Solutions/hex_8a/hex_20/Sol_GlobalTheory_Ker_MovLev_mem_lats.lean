-- Prove2me | solution 1 for GlobalTheory.Ker.MovLev.mem_lats
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:18:45.071518+00:00
-- url     : https://prove2.me/submissions/48e6b482-f2e6-4f1e-b988-7441094b3c1c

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
import Theorems.hex_16.hex_a7.Thm_GlobalTheory_Ker_MovLev_trivAt_fmt
import Theorems.hex_54.hex_8f.Thm_GlobalTheory_Ker_MovLev_agree_of_mov
import Theorems.hex_0b.hex_c3.Thm_GlobalTheory_Ker_MovLev_selfD_of_mov
import Theorems.hex_ca.hex_f0.Thm_GlobalTheory_Ker_MovLev_bar_algebraMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
theorem _root_.solution (C : Ctx S T) (Lv : SW.Level C.X) {g : GA D T} {L : Lt D.host.E T.rank} (hL : L.FG)
    (hm : IsMov (fmt T g) C.X.Λ L) (ht : TrivAt T (C.under Lv) g) : L ∈ Lv.lats := by
  let P : Submonoid (𝓞 D.host.F) :=
    { carrier := {s | IsCoprime (Ideal.span {s}) (C.under Lv)}
      one_mem' := Lev.cop_one
      mul_mem' := Lev.cop_mul }
  obtain ⟨s, hs, h1, h2⟩ := agree_of_mov (g := finHom T g) P (C.under Lv) (fun v hv => by
    obtain ⟨a, ha, ha'⟩ := SetLike.not_le_iff_exists.1 hv
    obtain ⟨y, i, hi, e⟩ := v.isMaximal.exists_inv ha'
    exact ⟨i, Lev.cop_iff.2 ⟨1, y * a, Ideal.mul_mem_left _ _ ha, by linear_combination e⟩, hi⟩)
    C.X.Λ_fg C.X.Λ_span hL hm (trivAt_fmt ht)
  refine ⟨selfD_of_mov C hL hm, _, ?_, h1, h2⟩
  obtain ⟨a, m, hm, e⟩ := Lev.cop_iff.1 hs
  have e' := congrArg (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)) e
  rw [map_add, map_mul, map_one] at e'
  exact IsCoprime.mul_right (Lev.cop_iff.2 ⟨_, _, hm, e'⟩)
    (Lev.cop_iff.2 ⟨_, _, Lev.mem_conjI.2 (by rw [bar_algebraMap]; exact hm), e'⟩)
end GlobalTheory.Ker.MovLev
