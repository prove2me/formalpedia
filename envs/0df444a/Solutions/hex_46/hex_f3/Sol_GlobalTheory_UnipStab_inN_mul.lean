-- Prove2me | solution 1 for GlobalTheory.UnipStab.inN_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:25:38.302957+00:00
-- url     : https://prove2.me/submissions/95d640db-648d-4111-b024-7017fbd7c3b2

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Theorems.hex_d7.hex_eb.Thm_GlobalTheory_UnipStab_map_Xa
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
namespace GlobalTheory.UnipStab
section One
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : HermSpace K V} {r : ℕ} (F : FlagD H r)
variable {F}
open NumberField in
open scoped Pointwise ENNReal Classical in
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : _root_.Formalism.HermitianLatticeCounting.S6.HermSpace K V} {r : ℕ} (F : _root_.Formalism.HermitianLatticeCounting.S6.FlagD H r) in
private theorem hermFlag_isotropic_eq_graded_lemma_4 : F.X = F.Xa r := rfl
open NumberField in
open scoped Pointwise ENNReal Classical in
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : _root_.Formalism.HermitianLatticeCounting.S6.HermSpace K V} {r : ℕ} (F : _root_.Formalism.HermitianLatticeCounting.S6.FlagD H r) in
variable {F} in
private theorem hermFlagUnipotent_maps_isotropic_lemma_3 {g : V →ₗ[K] V} (hg : F.InN g) {x : V}
    (hx : x ∈ F.X) : g x ∈ F.X := by
  rw [hermFlag_isotropic_eq_graded_lemma_4 F] at hx ⊢
  exact _root_.GlobalTheory.UnipStab.map_Xa hg r hx
end One
section Two
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  {H : HermSpace K V} {r : ℕ} (N : NF H r)
end Two
end GlobalTheory.UnipStab
end

set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.UnipStab
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : HermSpace K V} {r : ℕ} (F : FlagD H r)
variable {F}
open NumberField
open scoped Pointwise ENNReal Classical
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : _root_.Formalism.HermitianLatticeCounting.S6.HermSpace K V} {r : ℕ} (F : _root_.Formalism.HermitianLatticeCounting.S6.FlagD H r)
variable {F}
namespace GlobalTheory.UnipStab
namespace _root_.GlobalTheory.UnipStab
theorem _root_.solution {s t : V ≃ₗ[K] V} (hs : F.InN (s : V →ₗ[K] V))
    (ht : F.InN (t : V →ₗ[K] V)) : F.InN ((s * t : V ≃ₗ[K] V) : V →ₗ[K] V) := by
  have hs' := hs
  unfold _root_.Formalism.HermitianLatticeCounting.S6.FlagD.InN at hs ht ⊢
  obtain ⟨hsi, -, hse, hsy⟩ := hs
  obtain ⟨hti, -, hte, hty⟩ := ht
  refine ⟨fun x y => ?_, (s * t).bijective, fun a => ?_, fun y hy => ?_⟩
  · change H.B (s (t x)) (s (t y)) = H.B x y
    exact (hsi _ _).trans (hti _ _)
  · change s (t (F.e a.castSucc)) - F.e a.castSucc ∈ F.Xa a
    have h1 : s (t (F.e a.castSucc) - F.e a.castSucc) ∈ F.Xa a :=
      _root_.GlobalTheory.UnipStab.map_Xa hs' a (hte a)
    have h2 : s (F.e a.castSucc) - F.e a.castSucc ∈ F.Xa a := hse a
    have := add_mem h1 h2
    rwa [map_sub, sub_add_sub_cancel] at this
  · change s (t y) - y ∈ F.X
    have h1 : s (t y - y) ∈ F.X := hermFlagUnipotent_maps_isotropic_lemma_3 hs' (hty y hy)
    have h2 : s y - y ∈ F.X := hsy y hy
    have := add_mem h1 h2
    rwa [map_sub, sub_add_sub_cancel] at this
end _root_.GlobalTheory.UnipStab
end GlobalTheory.UnipStab
