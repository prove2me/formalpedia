-- Prove2me | solution 1 for GlobalTheory.Dict.ZGeo.geoInj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:06:36.484315+00:00
-- url     : https://prove2.me/submissions/32413905-ef5b-425b-a3c0-63f4cad98753

import Mathlib
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_67.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnalyticFibreIsotropicPointsInjectiveRoots
import Theorems.hex_a8.hex_a7.Thm_GlobalTheory_Dict_ZGeo_epi_spMap
import Theorems.hex_70.hex_91.Thm_GlobalTheory_Dict_ZGeo_sub_mem_of_ex_eq
import Theorems.hex_36.hex_af.Thm_GlobalTheory_Dict_ZGeo_nsmul_inv_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.ZGeo
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l} [Algebra c.F ℂ] {r g : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} {idx : Fin g ≃ X.Ψ × Fin r} {e : Fin g ≃ Lt1 Dw} {x : Frame X.Ψ r}
  {L : Lt E r} {y : FrPt Xo c ℂ} (A : AnFib X bas idx e x L y)
namespace GlobalTheory.Dict.ZGeo
theorem _root_.solution (hinj : Function.Injective (pv X idx x)) {n N : ℕ} (hN : 0 < N) {Jx : Type}
    (u : Jx → Matrix (Fin n) (Fin r) E) (hu : ∀ i i', (∀ b, ∃ u' ∈ L, u i b - u i' b = N • u') → i = i') :
    GeoInj Xo y.x (fun i b => A.ex (pv X idx x ((N : E)⁻¹ • u i b))) := by
  unfold GeoInj
  intro k _ ψ g hg i i' hii
  have hepi : Epi g := by
    have : Epi g.left := by
      rw [hg]
      exact epi_spMap ψ
    exact Over.epi_of_epi_left g
  apply hu
  intro b
  have hb : g ≫ A.ex (pv X idx x ((N : E)⁻¹ • u i b)) = g ≫ A.ex (pv X idx x ((N : E)⁻¹ • u i' b)) :=
    congrFun hii b
  have he := (cancel_epi g).1 hb
  refine ⟨(N : E)⁻¹ • u i b - (N : E)⁻¹ • u i' b, sub_mem_of_ex_eq A hinj he, ?_⟩
  rw [← smul_sub, nsmul_inv_smul hN]
end GlobalTheory.Dict.ZGeo
