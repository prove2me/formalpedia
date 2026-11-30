-- Prove2me | solution 1 for PositivityTheory.Xgn.TorusUniformizationCompact.chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:01:10.487186+00:00
-- url     : https://prove2.me/submissions/172de65e-04ba-4bc0-aad6-affa6c81adae

import Mathlib
import Definitions.hex_1b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToXQFst
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_a5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords
import Definitions.hex_d7.hex_e6.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TorusUniformizationCompact
import Theorems.hex_18.hex_92.Thm_PositivityTheory_Xgn_TorusUniformizationCompact_exists_best
import Theorems.hex_5c.hex_c5.Thm_PositivityTheory_Xgn_TorusUniformizationCompact_best_bound
import Theorems.hex_77.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchB_val_spec
import Theorems.hex_99.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchB_val_unique
import Theorems.hex_b1.hex_81.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchC_genMap_germ
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_00.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.TorusUnif
open scoped CategoryTheory.Obj
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TorusUniformizationCompact
open GlobalTheory.CompanionTheory.Ar.RootHt
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {κ : Type} {x : κ → Ω}
namespace PositivityTheory.Xgn.TorusUniformizationCompact
theorem _root_.solution [Finite κ] (hall : ∀ q : X, genPt ξ ⤳ q) (tie : CoordTie ℤ ξ x) {β : Type} (F : Ultrafilter β)
    (p : β → (Sp ℂ ⟶ X)) : ∃ U : X.Opens, IsAffineOpen U ∧ (∀ᶠ i in (F : Filter β), centre (p i) ∈ U) ∧
      ∀ t, t ∈ bdd (F : Filter β) p U := by
  obtain ⟨c, hc⟩ := Ultrafilter.eventually_exists_iff.1
    (Eventually.of_forall (f := (F : Filter β)) fun i => exists_best hall tie (p i))
  obtain ⟨i₀, hi₀⟩ := hc.exists
  have hx := hi₀.1
  obtain ⟨U, hU, hmem⟩ := tie.affine c hx
  have hin : ∀ z, Best ξ x c z → centre z ∈ U := by
    intro z hz
    refine (hmem _).2 ⟨hall _, hx, fun j => ?_⟩
    obtain ⟨r, hr, -⟩ := hz.2 j
    exact (ArchB.val_spec hr).2
  refine ⟨U, hU, hc.mono fun i hi => hin _ hi, fun t => ?_⟩
  have hp₀ := hin _ hi₀
  let e : Ω := genMap ξ ⟨centre (p i₀), hall _⟩ (X.presheaf.germ U _ hp₀ t)
  have he : ∀ {q : X} (hq : q ∈ U), genMap ξ ⟨q, hall q⟩ (X.presheaf.germ U q hq t) = e := by
    intro q hq
    show _ = genMap ξ ⟨centre (p i₀), hall _⟩ (X.presheaf.germ U _ hp₀ t)
    rw [ArchC.genMap_germ U (hall q) hq t, ArchC.genMap_germ U (hall _) hp₀ t]
  have hA : e ∈ Algebra.adjoin ℤ (Set.range fun j => x j / x c) :=
    (tie.ring c hx e).2 fun q hq => ⟨X.presheaf.germ U q.1 ((hmem q.1).2 ⟨q.2, hq⟩) t, he _⟩
  obtain ⟨C, hC⟩ := best_bound hall c e hA
  refine ⟨C, ?_⟩
  filter_upwards [hc] with i hi h
  obtain ⟨r, hr, hr'⟩ := hC _ hi
  have hv : ValAt ξ (p i) e (ev U (p i) h t) := ⟨hall _, _, he h, rfl⟩
  rw [ArchB.val_unique tie.gen hv hr]
  exact hr'
end PositivityTheory.Xgn.TorusUniformizationCompact
