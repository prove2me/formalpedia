-- Prove2me | solution 1 for GlobalTheory.UnipStab.pow_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:01:37.257065+00:00
-- url     : https://prove2.me/submissions/130fd669-ec6d-4518-8ee6-e3c78d169f1f

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Theorems.hex_1d.hex_6d.Thm_GlobalTheory_UnipStab_Xa_mono
import Theorems.hex_ed.hex_1b.Thm_GlobalTheory_UnipStab_inN_inv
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


section
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
namespace GlobalTheory.UnipStab
section One
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : HermSpace K V} {r : ℕ} (F : FlagD H r)
open NumberField in
open scoped Pointwise ENNReal Classical in
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : _root_.Formalism.HermitianLatticeCounting.S6.HermSpace K V} {r : ℕ} (F : _root_.Formalism.HermitianLatticeCounting.S6.FlagD H r) in
private theorem hermFlag_orthogonal_graded_of_basis_lemma_2 {n : ℕ} {y : V}
    (hy : ∀ a : Fin r, (a : ℕ) < n → H.B (F.e a.castSucc) y = 0) {x : V} (hx : x ∈ F.Xa n) :
    H.B x y = 0 := by
  unfold _root_.Formalism.HermitianLatticeCounting.S6.FlagD.Xa at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact hy a ha
  | zero => simp
  | add x z _ _ hx hz => simp [hx, hz]
  | smul c x _ hx => simp [hx]
variable {F}
open NumberField in
open scoped Pointwise ENNReal Classical in
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : _root_.Formalism.HermitianLatticeCounting.S6.HermSpace K V} {r : ℕ} (F : _root_.Formalism.HermitianLatticeCounting.S6.FlagD H r) in
variable {F} in
private theorem hermFlagUnipotent_sub_lowers_graded_lemma_6 {g : V →ₗ[K] V} (hg : F.InN g) (k : ℕ)
    {x : V} (hx : x ∈ F.Xa (k + 1)) : g x - x ∈ F.Xa k := by
  unfold _root_.Formalism.HermitianLatticeCounting.S6.FlagD.InN at hg
  obtain ⟨-, -, he, -⟩ := hg
  unfold _root_.Formalism.HermitianLatticeCounting.S6.FlagD.Xa at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    have hb' : (b : ℕ) < k + 1 := hb
    exact _root_.GlobalTheory.UnipStab.Xa_mono F (by omega) (he b)
  | zero => simp
  | add x z _ _ hx hz =>
    rw [map_add, add_sub_add_comm]
    exact add_mem hx hz
  | smul c x _ hx =>
    rw [map_smul, ← smul_sub]
    exact Submodule.smul_mem _ c hx
open NumberField in
open scoped Pointwise ENNReal Classical in
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : _root_.Formalism.HermitianLatticeCounting.S6.HermSpace K V} {r : ℕ} (F : _root_.Formalism.HermitianLatticeCounting.S6.FlagD H r) in
private theorem hermFlag_graded_zero_lemma_7 {x : V} (hx : x ∈ F.Xa 0) : x = 0 := by
  unfold _root_.Formalism.HermitianLatticeCounting.S6.FlagD.Xa at hx
  simpa using hx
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
theorem _root_.solution [FiniteDimensional K V]
    {s : V ≃ₗ[K] V} (hs : F.InN (s : V →ₗ[K] V)) :
    ((s : V →ₗ[K] V) - 1) ^ (2 * r + 1) = 0 := by
  have hs' := hs
  have hinv := _root_.GlobalTheory.UnipStab.inN_inv hs
  unfold _root_.Formalism.HermitianLatticeCounting.S6.FlagD.InN at hs hinv
  obtain ⟨hsi, -, -, hsy⟩ := hs
  obtain ⟨-, -, hie, -⟩ := hinv
  set u : V →ₗ[K] V := (s : V →ₗ[K] V) - 1 with hu
  have hu_apply : ∀ v, u v = s v - v := fun v => by simp [hu]
  have hdown : ∀ n ≤ r, ∀ v : V, ∀ b : Fin r, (b : ℕ) < n →
      H.B (F.e b.castSucc) ((u ^ n) v) = 0 := by
    intro n
    induction n with
    | zero => intro _ v b hb; exact absurd hb (Nat.not_lt_zero _)
    | succ n ih =>
      intro hn v b hb
      have hwperp := ih (by omega) v
      rw [pow_succ', Module.End.mul_apply]
      generalize (u ^ n) v = w at hwperp ⊢
      rw [hu_apply, map_sub]
      have h1 := hsi (s.symm (F.e b.castSucc)) w
      simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h1
      rw [h1]
      have hx : s.symm (F.e b.castSucc) - F.e b.castSucc ∈ F.Xa n :=
        _root_.GlobalTheory.UnipStab.Xa_mono F (by omega) (hie b)
      have h2 := hermFlag_orthogonal_graded_of_basis_lemma_2 F hwperp hx
      rw [map_sub, LinearMap.sub_apply] at h2
      exact h2
  have hX : ∀ v, u ((u ^ r) v) ∈ F.Xa r := fun v => by
    rw [hu_apply]
    exact hsy _ (fun b => hdown r le_rfl v b b.isLt)
  have hup : ∀ n m : ℕ, ∀ x ∈ F.Xa (m + n), (u ^ n) x ∈ F.Xa m := by
    intro n
    induction n with
    | zero => intro m x hx; simpa using hx
    | succ n ih =>
      intro m x hx
      rw [pow_succ, Module.End.mul_apply]
      refine ih m _ ?_
      rw [hu_apply]
      rw [← add_assoc] at hx
      exact hermFlagUnipotent_sub_lowers_graded_lemma_6 hs' _ hx
  have h21 : 2 * r + 1 = r + (1 + r) := by omega
  rw [h21, pow_add, pow_add, pow_one]
  ext v
  rw [Module.End.mul_apply, Module.End.mul_apply, LinearMap.zero_apply]
  apply hermFlag_graded_zero_lemma_7 F
  apply hup r 0
  rw [zero_add]
  exact hX v
end _root_.GlobalTheory.UnipStab
end GlobalTheory.UnipStab
