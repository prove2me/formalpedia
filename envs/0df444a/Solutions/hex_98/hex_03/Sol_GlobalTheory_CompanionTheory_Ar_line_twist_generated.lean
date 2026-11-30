-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.line_twist_generated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:56:23.520318+00:00
-- url     : https://prove2.me/submissions/70f47979-b134-4a1e-8743-4de7271512fb

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_0a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdUpdateDiv
import Definitions.hex_71.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PieceLocalizationAtElementStatement
import Definitions.hex_36.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineBundleGlobalGenerators
import Theorems.hex_9f.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_LineGen_unitAt_pow
import Theorems.hex_8a.hex_c1.Thm_GlobalTheory_CompanionTheory_Ar_LineGen_span_unit_mul
import Theorems.hex_3f.hex_cd.Thm_GlobalTheory_CompanionTheory_Ar_LineGen_piece_chart
import Theorems.hex_1a.hex_af.Thm_GlobalTheory_CompanionTheory_Ar_LineGen_exists_cover
import Theorems.hex_fd.hex_83.Thm_GlobalTheory_CompanionTheory_Ar_LineGen_exists_deg
import Theorems.hex_1e.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_LineGen_pair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.FlagBun.Sm GlobalTheory.CompanionTheory.Ar.LineGen
namespace GlobalTheory.CompanionTheory.Ar
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (κ : Type) [Finite κ] (x : κ → Ω) (Λ : Lat ξ Ω), CoordTie ℤ ξ x → Λ.IsVB 1 ⊤ → ∃ (n m : ℕ) (s : Fin (m + 1) → Ω), (∀ (p : Cpt ξ) (c : κ), InChart ξ x c p → ∀ i, s i / x c ^ n ∈ Λ p) ∧ ∀ (p : Cpt ξ) (c : κ), InChart ξ x c p → ∃ i, Λ.IsGenAt p (s i / x c ^ n) := by
  intro X Ω _ ξ κ _ x Λ hT hΛ
  classical
  let C := {c : κ // x c ≠ 0}
  choose U hU hUm using fun c : C => piece_chart hT c.2
  choose t ht hcov using fun c : C => exists_cover hT.gen (hU c) hΛ
  let I := Σ c : C, {a // a ∈ t c}
  let cc : I → κ := fun i => i.1.1
  let gg : I → Ω := fun i => i.2.1.1
  let bb : I → Ω := fun i => i.2.1.2
  have hcc : ∀ i, x (cc i) ≠ 0 := fun i => i.1.2
  have hgR : ∀ i, gg i ∈ chartSub x (cc i) := fun i => (ht i.1 _ i.2.2).1
  have hg0 : ∀ i, gg i ≠ 0 := fun i => (ht i.1 _ i.2.2).2.1
  have hb0 : ∀ i, bb i ≠ 0 := fun i => (ht i.1 _ i.2.2).2.2.1
  have hΛi : ∀ (i : I) (q : Cpt ξ), InChart ξ x (cc i) q → unitAt ξ q (gg i) →
      Λ q = Submodule.span (regAt ξ q) {bb i} :=
    fun i q hq hu => (ht i.1 _ i.2.2).2.2.2 q ((hUm i.1 q).2 hq) hu

  choose e₀ he₀ using fun ij : I × I => exists_deg x (hcc ij.1) (hcc ij.2) (hgR ij.1)
  obtain ⟨e, he⟩ := Finite.exists_le e₀

  choose M₀ hM₀ using fun ij : I × I => pair hT (hcc ij.1) (hcc ij.2) (hgR ij.1) (hg0 ij.1) (hgR ij.2)
    (hg0 ij.2) (hb0 ij.2) (hΛi ij.1) (hΛi ij.2) (he₀ ij e (he ij))
  obtain ⟨M, hM⟩ := Finite.exists_le M₀
  let n : ℕ := (e + 1) * M
  let T : I → Ω := fun i => x (cc i) ^ n * gg i ^ M * bb i
  have hpatch : ∀ (p : Cpt ξ) (c : κ), InChart ξ x c p → ∃ j : I, cc j = c ∧ unitAt ξ p (gg j) := by
    intro p c hp
    obtain ⟨a, ha, hu⟩ := hcov ⟨c, hp.1⟩ p ((hUm ⟨c, hp.1⟩ p).2 hp)
    exact ⟨⟨⟨c, hp.1⟩, ⟨a, ha⟩⟩, rfl, hu⟩
  have hsec : ∀ (i : I) (p : Cpt ξ) (c : κ), InChart ξ x c p → T i / x c ^ n ∈ Λ p := by
    intro i p c hp
    obtain ⟨j, rfl, hu⟩ := hpatch p c hp
    have h := hM₀ (i, j) M (hM (i, j)) p hp hu
    have e1 : T i / x (cc j) ^ n = (x (cc i) / x (cc j)) ^ n * gg i ^ M * bb i := by
      simp only [T, div_pow]
      ring
    rw [e1]
    exact h
  obtain ⟨k, ⟨eq⟩⟩ := Finite.exists_equiv_fin (Option I)
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := by
    cases k with
    | zero => exact (eq none).elim0
    | succ m => exact ⟨m, rfl⟩
  refine ⟨n, m, fun l => (eq.symm l).elim 0 T, fun p c hp l => ?_, fun p c hp => ?_⟩
  · show Option.elim (eq.symm l) 0 T / x c ^ n ∈ Λ p
    cases eq.symm l with
    | none =>
      show (0 : Ω) / x c ^ n ∈ Λ p
      rw [zero_div]
      exact zero_mem _
    | some i => exact hsec i p c hp
  · obtain ⟨j, rfl, hu⟩ := hpatch p c hp
    refine ⟨eq (some j), ?_⟩
    have e1 : (eq.symm (eq (some j))).elim 0 T / x (cc j) ^ n = gg j ^ M * bb j := by
      have := pow_ne_zero n (hcc j)
      simp only [Equiv.symm_apply_apply, Option.elim, T]
      field_simp
    show Lat.IsGenAt Λ p ((eq.symm (eq (some j))).elim 0 T / x (cc j) ^ n)
    rw [e1]
    refine ⟨mul_ne_zero (pow_ne_zero _ (hg0 j)) (hb0 j), ?_⟩
    rw [span_unit_mul (unitAt_pow hu M)]
    exact hΛi j p hp hu
end GlobalTheory.CompanionTheory.Ar
