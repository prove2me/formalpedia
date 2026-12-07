-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.BlockMirrorMap.grow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:08:51.143216+00:00
-- url     : https://prove2.me/submissions/f37c0883-f9e2-472f-8a72-c583084b0eb3

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_14.hex_09.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_BlockMirrorMap
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.BlockMirrorMap
namespace PositivityTheory.AdelicQuotientData.BlockMirrorMap
theorem _root_.solution {G X : Type} [TopologicalSpace G] [MulOneClass G] [ContinuousMul G] {Q : X → Prop}
    {bl bi : G → Prop} {B B' : Set G → X → Prop}
    (hbl : ∀ a b, bl a → bl b → bl (a * b)) (hi : ∀ c, bi c → bl c)
    (h : ∀ U ∈ 𝓝 (1 : G), ∃ x C, C ⊆ U ∧ Q x ∧ (∀ c ∈ C, bl c) ∧ B C x)
    (hs : ∀ U ∈ 𝓝 (1 : G), ∀ x C, Q x → B C x →
      ∃ x' C₀, C₀ ⊆ U ∧ Q x' ∧ (∀ c ∈ C₀, bi c) ∧ B' (Set.image2 (· * ·) C C₀) x') :
    ∀ U ∈ 𝓝 (1 : G), ∃ x C, C ⊆ U ∧ Q x ∧ (∀ c ∈ C, bl c) ∧ B' C x := by
  intro U hU
  obtain ⟨V, hV, hVU⟩ := exists_nhds_one_split hU
  obtain ⟨x, C, hCV, hQ, hbC, hB⟩ := h V hV
  obtain ⟨x', C₀, hC₀V, hQ', hb₀, hB'⟩ := hs V hV x C hQ hB
  refine ⟨x', Set.image2 (· * ·) C C₀, ?_, hQ', ?_, hB'⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact hVU a (hCV ha) b (hC₀V hb)
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact hbl a b (hbC a ha) (hi b (hb₀ b hb))
end PositivityTheory.AdelicQuotientData.BlockMirrorMap
