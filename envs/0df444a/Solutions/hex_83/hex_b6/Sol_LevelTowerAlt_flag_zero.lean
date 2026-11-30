-- Prove2me | solution 1 for LevelTowerAlt.flag_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:36:42.164317+00:00
-- url     : https://prove2.me/submissions/f4b8c256-2946-41f5-88b3-7a453ec83a2b

import Mathlib
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_e5.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializesOfUnits
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_d5.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsJoinBlocksStatement
import Definitions.hex_8d.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGenericStatement
import Definitions.hex_ac.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeDominantCompatStatement
import Definitions.hex_42.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackMapStatement
import Definitions.hex_74.hex_92.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsJoin
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_b4.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists
import Theorems.hex_a6.hex_d3.Thm_GlobalTheory_T_lie_lattice_dominant_compat
import Theorems.hex_0a.hex_6d.Thm_GlobalTheory_T_lie_model_pullback_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
noncomputable section
open LevelTowerAlt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S : Finset ℕ}
  {Ω : Type} [Field Ω] {K K' : Type} [Fintype K] [Fintype K'] {J : K → Type} {J' : K' → Type}
  {y : (Σ k, J k) → Ω} {y' : (Σ k, J' k) → Ω}
namespace LevelTowerAlt
theorem _root_.solution [∀ k, Fintype (J k)] (B : HodgeCpt Y S y) (d : ℕ) (hc : B.IsCover d) (h0 : D.p + D.q = 0) :
    Nonempty B.Flag := by
  have hrk : ∀ s, labelRk D s = 0 := by
    rintro (τ | τ)
    · show D.p = 0; omega
    · show D.q = 0; omega
  haveI : ∀ s, IsEmpty (Fin (labelRk D s)) := fun s => by rw [hrk s]; infer_instance
  have hV : ∀ s, B.Vgen s = ⊥ := fun s => by
    obtain ⟨U, -, b, hb, -⟩ := B.vb s ⟨_, specializes_rfl⟩ trivial
    refine hb.symm.trans ?_
    rw [Set.range_eq_empty, Submodule.span_empty]
  obtain ⟨Li₀, _, _, ⟨M₀⟩⟩ := GlobalTheory.CompanionTheory.Ar.lieModel_exists Y.X Y.t.G B.Ω₀ B.ξ₀
  obtain ⟨j, hj⟩ := GlobalTheory.T.lie_model_pullback_map Y.X B.X B.Ω₀ Ω B.ξ₀ B.ξ B.f B.fn Y.t.G B.t.G B.m.φ Li₀ B.Li M₀ B.M B.fn_over B.m.cart
  obtain ⟨hext, -, -⟩ := GlobalTheory.T.lie_lattice_dominant_compat Y.X B.X B.Ω₀ Ω B.ξ₀ B.ξ B.f B.fn Y.t.G B.t.G B.m.φ Li₀ B.Li M₀ B.M j B.gen₀
    B.tie.gen B.fn_over B.m.cart Y.t.semi.smooth hj
  refine ⟨{ b := fun _ => isEmptyElim, sub := fun s p _ => ?_, Li₀ := Li₀, M₀ := M₀, j := j, j_pt := hj,
            V₀ := fun _ => ⊥, V₀_mem := fun s e => ?_, deg := d, generic := ?_ }⟩
  · obtain ⟨U, hU, b, -, hb⟩ := B.vb s p trivial
    exact ⟨U, hU, b, fun _ => by rw [Subsingleton.elim b isEmptyElim], hb⟩
  · rw [hV, Submodule.mem_bot, Submodule.mem_bot]
    refine ⟨fun h => by rw [h, map_zero], fun h => by_contra fun hne => ?_⟩
    have := hext.2 1 (fun _ => e) (linearIndependent_unique_iff.2 hne)
    exact this.ne_zero 0 h
  · letI := B.fn.toAlgebra
    refine ⟨fun _ => isEmptyElim, fun _ => 0, fun s => ⟨linearIndependent_empty_type, ?_⟩, hext.1,
      fun _ => linearIndependent_empty_type, fun _ => linearIndependent_empty_type, fun _ => isEmptyElim,
      fun _ => isEmptyElim, fun s i => congrArg (fun b => flagStep Ω b i) (Subsingleton.elim _ _), ?_, hc.1, ?_⟩
    · rw [Set.range_eq_empty, Submodule.span_empty]
    · haveI : IsEmpty (Σ σ : CMType H ⊕ CMType H,
          {lk : Fin (labelRk D σ) × Fin (labelRk D σ) // lk.2 < lk.1}) := ⟨fun q => isEmptyElim q.2.1.1⟩
      exact algebraicIndependent_empty_type
    · haveI : IsEmpty (Σ σ : CMType H ⊕ CMType H, Fin (labelRk D σ) × Fin (labelRk D σ)) :=
        ⟨fun q => isEmptyElim q.2.1⟩
      rw [Set.range_eq_empty, IntermediateField.adjoin_empty, IntermediateField.finrank_bot']
      exact hc.2
end LevelTowerAlt
