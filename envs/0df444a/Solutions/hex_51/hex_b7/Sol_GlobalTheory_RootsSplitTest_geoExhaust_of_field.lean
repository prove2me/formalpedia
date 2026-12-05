-- Prove2me | solution 1 for GlobalTheory.RootsSplitTest.geoExhaust_of_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T22:52:12.284487+00:00
-- url     : https://prove2.me/submissions/09d2baa2-be4f-4c29-b389-d040e1b3054a

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_SplittingOfRoots
import Definitions.hex_83.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsotropicGroupLatticeClassRepresentatives
import Definitions.hex_13.hex_08.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InZhGeoInjStable
import Definitions.hex_e9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHom
import Definitions.hex_d8.hex_3e.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_PowSqEqOneOfKilledBy
import Theorems.hex_7b.hex_5c.Thm_GlobalTheory_inZh_geoInj_stable
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RootsSplitTest
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor NumberField
open Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.SplittingOfRoots
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
namespace GlobalTheory.RootsSplitTest
theorem _root_.solution {n : ℕ} (Λ : GenLat E n) (N : ℕ) {S : Type} [CommRing S] (x0 : Sp S ⟶ Xo.X)
    (z : Fin (Λ.zCard N (Dw.p + Dw.q)) → Fin n → (ptO Xo x0 ⟶ Xo.univ.t.G))
    (hf : ∀ (k : Type) [Field k] (x : Sp k ⟶ Xo.X)
      (w : Fin (Λ.zCard N (Dw.p + Dw.q)) → Fin n → (ptO Xo x ⟶ Xo.univ.t.G)),
      (∀ i, InZh Xo Λ N (w i)) → GeoInj Xo x w → ∀ a, InZh Xo Λ N a → ∃ i, w i = a)
    (hz : ∀ i, InZh Xo Λ N (z i)) (hg : GeoInj Xo x0 z) : GeoExhaust Xo Λ N x0 z := by
  intro k _ ψ g hgl a ha
  obtain ⟨hp₁, -, hp₃, -⟩ := GlobalTheory.inZh_geoInj_stable E H Dw l Xo n Λ N
  obtain ⟨i, hi⟩ := hf k _ (fun i b => g ≫ z i b) (fun i => hp₁ _ _ g _ (hz i))
    (hp₃ _ _ _ _ ψ g hgl _ z hg) a ha
  exact ⟨i, fun b => (congrFun hi b).symm⟩
end GlobalTheory.RootsSplitTest
