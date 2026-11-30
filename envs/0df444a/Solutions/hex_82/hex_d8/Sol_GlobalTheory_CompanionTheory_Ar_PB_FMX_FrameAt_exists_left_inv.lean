-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt.exists_left_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:18:09.0188+00:00
-- url     : https://prove2.me/submissions/fd5168eb-d33e-486d-9ab4-9dcf9707ba1b

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_95.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameChangeByUnitMatrix
import Definitions.hex_0a.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameMinorValuation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
open AlgebraicGeometry CategoryTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
theorem _root_.solution {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {E : Type}
    [AddCommGroup E] [Module Ω E] {κ : Type} {x : κ → Ω} {L : Lat ξ E} {r n m : ℕ} {φ : Fin n → Module.Dual Ω E}
    (hg : IsTwistGen ξ x L m φ) {q : Cpt ξ} {c : κ} (hc : InChart ξ x c q) {b : Fin r → E}
    (hb : L.IsFrameAt b q) (a : Fin r) :
    ∃ g : Fin n → Ω, (∀ j, g j ∈ regAt ξ q) ∧ ∀ k, ∑ j, g j * (φ j (b k) / x c ^ m) = if a = k then 1 else 0 := by
  classical
  have hbL : ∀ k, b k ∈ L q := fun k => by rw [hb.2]; exact Submodule.subset_span ⟨k, rfl⟩
  let Bs := Module.Basis.span hb.1
  obtain ⟨w, hw⟩ := LinearMap.exists_extend (Bs.coord a)
  have hwb : ∀ k, w (b k) = if a = k then 1 else 0 := fun k => by
    have h1 := LinearMap.congr_fun hw (Bs k)
    have h2 : ((Bs k : Submodule.span Ω (Set.range b)) : E) = b k := by
      rw [Module.Basis.span_apply]
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h1
    rw [h2] at h1
    rw [h1, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp only [eq_comm]
  have hreg : ∀ e ∈ L q, w e ∈ regAt ξ q := fun e he => by
    rw [hb.2] at he
    induction he using Submodule.span_induction with
    | mem e he =>
      obtain ⟨k, rfl⟩ := he
      rw [hwb]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    | zero => simp
    | add e e' _ _ h1 h2 => simpa using add_mem h1 h2
    | smul t e _ h1 =>
      have : w (t • e) = (t : Ω) * w e := (w.map_smul (t : Ω) e)
      rw [this]
      exact mul_mem t.2 h1
  obtain ⟨g, hg1, hg2⟩ := hg.2 q c hc w hreg
  exact ⟨g, hg1, fun k => by rw [← hwb k, hg2 _ (hbL k)]⟩
end GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
