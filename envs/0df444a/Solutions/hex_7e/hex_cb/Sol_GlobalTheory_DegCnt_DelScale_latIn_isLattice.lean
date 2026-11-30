-- Prove2me | solution 1 for GlobalTheory.DegCnt.DelScale.latIn_isLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:31:34.550049+00:00
-- url     : https://prove2.me/submissions/f7c13728-d9c5-4e13-9662-596f9432258a

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_81.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeDiscriminantOrderNeZeroUnimodula
import Definitions.hex_eb.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeOfLatMod
import Theorems.hex_1e.hex_15.Thm_GlobalTheory_DegCnt_DelScale_le_of_latMod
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
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.DelScale
open GlobalTheory.Mass GlobalTheory.Mass.DiscOrder
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable {S I C : Submodule K V} (p : V →ₗ[K] V) (hCS : C ≤ S) (hpC : ∀ x ∈ S, p x ∈ C)
  (hpI : ∀ x, x - p x ∈ I) (hI : ∀ x ∈ I, p x = 0) (hC : ∀ x ∈ C, p x = x)
omit [NumberField K] [StarRing K] [FiniteDimensional K V]
include hCS hpC hpI hI hC
namespace GlobalTheory.DegCnt.DelScale
theorem _root_.solution {M : Submodule (𝓞 K) V} (hM : IsLatMod M S I) :
    Submodule.IsLattice K (latIn C M) := by
  obtain ⟨h1, h2⟩ := le_of_latMod hM
  obtain ⟨⟨N, hfg, hN⟩, hs⟩ := hM
  have hp : ∀ x ∈ M, p x ∈ M := fun x hx => by simpa using M.sub_mem hx (h1 (hpI x))
  constructor
  · apply Submodule.fg_of_fg_map_injective (C.subtype.restrictScalars (𝓞 K)) C.injective_subtype
    have : (latIn C M).map (C.subtype.restrictScalars (𝓞 K)) = N.map (p.restrictScalars (𝓞 K)) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hy' : (y : V) ∈ N ⊔ rs (𝓞 K) I := hN ▸ hy
        obtain ⟨n, hn, i, hi, e⟩ := Submodule.mem_sup.1 hy'
        refine ⟨n, hn, ?_⟩
        change p n = y
        rw [← hC y y.2, ← e, map_add, hI i hi, add_zero]
      · rintro ⟨n, hn, rfl⟩
        have hn' : n ∈ M := hN ▸ Submodule.mem_sup_left hn
        exact ⟨⟨p n, hpC n (h2 hn')⟩, hp n hn', rfl⟩
    rw [this]
    exact hfg.map _
  · have key : ∀ x ∈ Submodule.span K (M : Set V),
        p x ∈ (Submodule.span K (latIn C M : Set C)).map C.subtype := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact ⟨⟨p x, hpC x (h2 hx)⟩, Submodule.subset_span (hp x hx), rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ a b => rw [map_add]; exact add_mem a b
      | smul r x _ a => rw [map_smul]; exact Submodule.smul_mem _ _ a
    rw [eq_top_iff]
    intro c _
    obtain ⟨y, hy, e⟩ := key c (hs ▸ hCS c.2)
    rw [hC c c.2] at e
    rwa [← Subtype.ext (show (y : V) = c from e)]
end GlobalTheory.DegCnt.DelScale
