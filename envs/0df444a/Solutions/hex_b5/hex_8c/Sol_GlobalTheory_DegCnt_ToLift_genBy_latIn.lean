-- Prove2me | solution 1 for GlobalTheory.DegCnt.ToLift.genBy_latIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:31:34.865253+00:00
-- url     : https://prove2.me/submissions/a743effd-f940-4bf9-828a-e52711ee7bf3

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_eb.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeOfLatMod
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_3e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairDefinitePartLatticeDiscriminantEqQuotienStatement
import Definitions.hex_86.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHermIsometryGraphModScalarFlagPairIotaStatement
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairDefiniteThetaLatticeLeFixedIndexBoundStatement
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteLiftEmbeddedDatumOfTerm
import Theorems.hex_29.hex_fe.Thm_GlobalTheory_DegCnt_ToLift_exists_proj
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_70.hex_b0.Thm_GlobalTheory_DegCnt_Compl_key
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
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.ToLift
open GlobalTheory.Mass GlobalTheory.DegCnt.DelScale
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {S I C : Submodule K V}
namespace GlobalTheory.DegCnt.ToLift
theorem _root_.solution (hS : S = C ⊔ I) (hd : C ⊓ I = ⊥) {A B : Submodule (𝓞 K) V} {e : ℕ}
    (hB : rs (𝓞 K) I ≤ B) (hA : A ≤ rs (𝓞 K) S) (h : GenBy A B e) : GenBy (latIn C A) (latIn C B) e := by
  obtain ⟨p, hpC, hpI, -, hpC1⟩ := exists_proj hS hd
  unfold GenBy at h ⊢
  obtain ⟨t, ht, rfl⟩ := h
  have hBA : B ≤ B ⊔ Submodule.span (𝓞 K) (t : Set V) := le_sup_left
  have htA : Submodule.span (𝓞 K) (t : Set V) ≤ B ⊔ Submodule.span (𝓞 K) (t : Set V) := le_sup_right
  have hpB : ∀ x ∈ B, p x ∈ B := fun x hx => by
    have h1 : x - p x ∈ B := hB (hpI x)
    simpa using B.sub_mem hx h1
  have hpA : ∀ x ∈ B ⊔ Submodule.span (𝓞 K) (t : Set V),
      p x ∈ B ⊔ Submodule.span (𝓞 K) (t : Set V) := fun x hx => by
    have h1 : x - p x ∈ B ⊔ Submodule.span (𝓞 K) (t : Set V) := hBA (hB (hpI x))
    simpa using (B ⊔ Submodule.span (𝓞 K) (t : Set V)).sub_mem hx h1
  refine ⟨(t.image p).subtype (· ∈ C), ?_, ?_⟩
  · rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ht)
  apply le_antisymm
  · intro y hy
    change (y : V) ∈ B ⊔ Submodule.span (𝓞 K) (t : Set V) at hy
    obtain ⟨b, hb, s, hs, hbs⟩ := Submodule.mem_sup.1 hy
    have hbS : b ∈ S := hA (hBA hb)
    have key : p s ∈ (Submodule.span (𝓞 K) (((t.image p).subtype (· ∈ C) : Finset C) : Set C)).map
        (C.subtype.restrictScalars (𝓞 K)) := by
      have hmap : p s ∈ (Submodule.span (𝓞 K) (t : Set V)).map (p.restrictScalars (𝓞 K)) := ⟨s, hs, rfl⟩
      rw [Submodule.map_span] at hmap
      refine (Submodule.span_le.2 ?_) hmap
      rintro _ ⟨v, hv, rfl⟩
      have hvC : p v ∈ C := hpC v (hA (htA (Submodule.subset_span hv)))
      refine ⟨⟨p v, hvC⟩, Submodule.subset_span ?_, rfl⟩
      exact Finset.mem_subtype.2 (Finset.mem_image_of_mem p hv)
    obtain ⟨z, hz, hzs⟩ := key
    have hpbC : p b ∈ C := hpC b hbS
    have hpb : (⟨p b, hpbC⟩ : C) ∈ latIn C B := hpB b hb
    have hy' : y = ⟨p b, hpbC⟩ + z := by
      apply Subtype.ext
      rw [Submodule.coe_add]
      show (y : V) = p b + (C.subtype.restrictScalars (𝓞 K)) z
      rw [hzs, ← map_add, hbs, hpC1 y y.2]
    rw [hy']
    exact Submodule.add_mem_sup hpb hz
  · rw [sup_le_iff]
    constructor
    · intro x hx
      exact Submodule.mem_sup_left hx
    · rw [Submodule.span_le]
      intro z hz
      have hz' : (z : V) ∈ t.image p := Finset.mem_subtype.1 hz
      obtain ⟨v, hv, hvz⟩ := Finset.mem_image.1 hz'
      show (z : V) ∈ B ⊔ Submodule.span (𝓞 K) (t : Set V)
      rw [← hvz]
      exact hpA v (htA (Submodule.subset_span hv))
end GlobalTheory.DegCnt.ToLift
