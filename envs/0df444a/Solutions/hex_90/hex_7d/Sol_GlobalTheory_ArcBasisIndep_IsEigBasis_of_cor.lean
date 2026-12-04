-- Prove2me | solution 1 for GlobalTheory.ArcBasisIndep.IsEigBasis.of_cor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:04:48.329653+00:00
-- url     : https://prove2.me/submissions/91d4202c-8f67-4fbf-ac86-049c9b315d59

import Mathlib
import Definitions.hex_a4.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_FinLocalCutAt
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantLieBasisArcGroup
import Definitions.hex_95.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantEigenbasisIndependentOfWitness
import Theorems.hex_e7.hex_a2.Thm_GlobalTheory_ArcBasisIndep_exists_cor_right
import Theorems.hex_cd.hex_72.Thm_GlobalTheory_ArcBasisIndep_Cor_gtComb_iff
import Theorems.hex_ad.hex_f0.Thm_GlobalTheory_ArcBasisIndep_gtTanR_iff
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_c7.hex_09.Thm_GlobalTheory_ConstLie_exists_gtComb
import Theorems.hex_36.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieComb_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcBasisIndep
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ConstLie GlobalTheory.ArcQ
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.TorusModel Formalism.L2.Pj Matrix
open ReciprocityTheory.ChartRestriction.G.Chart (prodPts isLieComb_iff)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {A : Type} [CommRing A]
  [IsDomain A] {b : O →+* A} (hG : GlobalFnsSt) {a : ArcIn Dw l β A b}
variable [IsLocalRing A] [IsNoetherianRing A] {χ : Sp (PowerSeries A) ⟶ Y.X} (W : Wit Y a χ)
include hG
include W
namespace GlobalTheory.ArcBasisIndep
namespace IsEigBasis
theorem _root_.solution {O' : Type} [CommRing O'] {β' : O' →+* c.F} {Y' : Model Xo c β'} {b' : O' →+* A}
    {a' : ArcIn Dw l β' A b'} {χ' : Sp (PowerSeries A) ⟶ Y'.X} (W' : Wit Y' a' χ')
    {p : IsPullDeg (RingHom.id A) a.D₀ a'.D₀} (hl : ∀ (x : 𝓞 E) y, p.xe (x • y) = x • p.xe y)
    (ho : letI := H.starRing; ∀ x : 𝓞 E, (a'.oa.onB.act x).left ≫ prj p = prj p ≫ (a.oa.onB.act x).left)
    {r : 𝓞 E →+* A} {m : ℕ} {u : Fin m → GtPt a.D₀ (epsR A)} {u' : Fin m → GtPt a'.D₀ (epsR A)}
    (hu : ∀ k, Cor p (u' k) (u k)) (h : IsEigBasis hG r u) : IsEigBasis hG r u' := by
  letI := H.starRing
  obtain ⟨o, ho₀⟩ := exists_gtComb (D := a.D₀) (m := 0) Fin.elim0 Fin.elim0
  obtain ⟨o', ho'⟩ := exists_cor_left p hG o
  have ho₁ : GtComb (m := 0) Fin.elim0 Fin.elim0 o' := (Cor.gtComb_iff hG _ (fun i => i.elim0) ho').2 ho₀
  have tan : ∀ ν' ν, Cor p ν' ν → (GtTanR ν' ↔ GtTanR ν) := fun ν' ν q =>
    (gtTanR_iff hG W' ν' ho₁).trans ((Cor.gtComb_iff hG _ (fun _ => q) ho').trans (gtTanR_iff hG W ν ho₀).symm)
  have eig : ∀ ν' ν, Cor p ν' ν → (IsEig hG r ν' ↔ IsEig hG r ν) := fun ν' ν q =>
    forall_congr' fun x => Cor.gtComb_iff hG _ (fun _ => q) (q.smulPt hG a'.oa a.oa hl ho x)
  refine ⟨fun k => ⟨(tan _ _ (hu k)).2 (h.1 k).1, (eig _ _ (hu k)).2 (h.1 k).2⟩, fun ν' ht he => ?_⟩
  obtain ⟨ν, q⟩ := exists_cor_right p hG ν'
  exact (existsUnique_congr fun cf => Cor.gtComb_iff hG cf hu q).2 (h.2 ν ((tan _ _ q).1 ht) ((eig _ _ q).1 he))
end IsEigBasis
end GlobalTheory.ArcBasisIndep
