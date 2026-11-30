-- Prove2me | solution 1 for GlobalTheory.ZH.WeightBundle.exists_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:00:41.516656+00:00
-- url     : https://prove2.me/submissions/900d24fe-7def-41d2-829a-da4c384ecf44

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecializesIsLocalization
import Definitions.hex_69.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemSpanRowsOfForallValuationRing
import Definitions.hex_f7.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NsmulEqZeroOfCast
import Theorems.hex_2c.hex_02.Thm_GlobalTheory_ZH_WeightBundle_span_gens_eq
import Theorems.hex_c1.hex_f6.Thm_GlobalTheory_ZH_exists_lat_of_height_le_one
import Theorems.hex_21.hex_2b.Thm_GlobalTheory_ZH_normalModel_height_le_one
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.WeightBundle
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : ThetaSys o Ω)
variable (M : RatModel o Ω)
namespace GlobalTheory.ZH.WeightBundle
theorem _root_.solution : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (M : RatModel o Ω) (U₀ : M.Z.Opens), S.admitted M U₀ → JacobsonSpace M.Z → ((∀ ξ : M.Z, S.IsoFree (S.TT M ξ) ∧ S.perp (S.TT M ξ) = S.HH M ξ) ∧ (∀ ξ z : M.Z, ξ ⤳ z → S.supI M z ⊆ S.supI M ξ) ∧ (∀ ξ ∈ U₀, S.TT M ξ = ⊥) ∧ (∀ (ξ : M.Z) (W : M.Z.Opens), ξ ∈ W → ∃ x ∈ W, IsClosed ({x} : Set M.Z) ∧ ξ ⤳ x ∧ S.supI M x = S.supI M ξ)) → (∀ (ξ : M.Z) (c : S.TT M ξ →+ ZMod S.N), S.FF (S.TT M ξ) c ≠ 0) → (∀ z ξ : M.Z, IsClosed ({z} : Set M.Z) → ξ ⤳ z → ValuationRing (M.O ξ) → Submodule.span (M.O ξ) {v | ∃ (c : S.TT M z →+ ZMod S.N) (k : _) (x₀ : S.Gam) (i : S.J), M.Div (S.FF (S.TT M z) c) k z ∧ x₀ ∈ S.supI M z ∧ v = fun j => S.th x₀ / S.FF _ c k * algebraMap o Ω (S.proj _ c j i)} = Submodule.span (M.O ξ) {v | ∃ (c : S.TT M ξ →+ ZMod S.N) (k : _) (x₀ : S.Gam) (i : S.J), M.Div (S.FF (S.TT M ξ) c) k ξ ∧ x₀ ∈ S.supI M ξ ∧ v = fun j => S.th x₀ / S.FF _ c k * algebraMap o Ω (S.proj _ c j i)}) → (∀ z : M.Z, ∃ (b : Matrix S.J S.J Ω) (W : M.Z.Opens), z ∈ W ∧ b.det ≠ 0 ∧ ∀ x ∈ W, Submodule.span (M.O x) {v | ∃ (c : S.TT M z →+ ZMod S.N) (k : _) (x₀ : S.Gam) (i : S.J), M.Div (S.FF (S.TT M z) c) k z ∧ x₀ ∈ S.supI M z ∧ v = fun j => S.th x₀ / S.FF _ c k * algebraMap o Ω (S.proj _ c j i)} = Submodule.span (M.O x) (Set.range b)) → ∃ EE : M.Lat S.J, (∀ z : M.Z, IsClosed ({z} : Set M.Z) → EE.E z = Submodule.span (M.O z) {v | ∃ (c : S.TT M z →+ ZMod S.N) (k : _) (x₀ : S.Gam) (i : S.J), M.Div (S.FF (S.TT M z) c) k z ∧ x₀ ∈ S.supI M z ∧ v = fun j => S.th x₀ / S.FF _ c k * algebraMap o Ω (S.proj _ c j i)}) ∧ ∀ z ∈ U₀, EE.E z = Submodule.span (M.O z) (Set.range fun i => Pi.single i (1 : Ω)) := by
  intro o Ω _ _ _ hb S M U₀ hA hJ h0 hF hht hloc
  have := hb.ded
  choose b W hW hb0 hbW using hloc
  have hn := hA.1.normal
  obtain ⟨EE, h1, h2⟩ := GlobalTheory.ZH.exists_lat_of_height_le_one o Ω M hn S.J b
    (fun ξ => Submodule.span (M.O ξ) (gens S M ξ)) hb0 (by
      intro z hz
      have hfin := (GlobalTheory.ZH.normalModel_height_le_one o Ω M hn z).2.2 U₀ hA.1.ne
      have hfin' : {ξ : M.Z | (ξ ∉ U₀ ∧ ValuationRing (M.O ξ)) ∧ ¬ ξ ⤳ z}.Finite :=
        hfin.subset fun _ h => h.1
      have hcl : IsClosed (⋃ ξ ∈ {ξ : M.Z | (ξ ∉ U₀ ∧ ValuationRing (M.O ξ)) ∧ ¬ ξ ⤳ z}, closure {ξ}) :=
        hfin'.isClosed_biUnion fun _ _ => isClosed_closure
      refine ⟨W z ⊓ ⟨_, hcl.isOpen_compl⟩, ⟨hW z, ?_⟩, ?_⟩
      · intro h
        obtain ⟨ξ, hξ, h⟩ := Set.mem_iUnion₂.1 h
        exact hξ.2 (specializes_iff_mem_closure.2 h)
      · rintro ξ ⟨hξW, hξ⟩ hv
        rw [← hbW z ξ hξW]
        by_cases hU : ξ ∈ U₀
        · exact (span_gens_eq S M hA z (h0.1 z).1 (hF z) hU).trans
            (span_gens_eq S M hA ξ (h0.1 ξ).1 (hF ξ) hU).symm
        · refine hht z ξ hz ?_ hv
          by_contra hs
          exact hξ (Set.mem_iUnion₂.2 ⟨ξ, ⟨⟨hU, hv⟩, hs⟩, subset_closure rfl⟩))
  refine ⟨EE, fun z hz => (h1 z hz).trans (hbW z z (hW z)).symm, ?_⟩
  refine h2 U₀ (Matrix.of fun i => Pi.single i 1) ?_
    fun ξ hξ _ => span_gens_eq S M hA ξ (h0.1 ξ).1 (hF ξ) hξ
  have : (Matrix.of fun i => Pi.single i 1 : Matrix S.J S.J Ω) = 1 := by
    ext i j
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [this, Matrix.det_one]
  exact one_ne_zero
end GlobalTheory.ZH.WeightBundle
