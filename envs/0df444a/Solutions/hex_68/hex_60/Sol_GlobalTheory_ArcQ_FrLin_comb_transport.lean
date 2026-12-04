-- Prove2me | solution 1 for GlobalTheory.ArcQ.FrLin.comb_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:49:47.150635+00:00
-- url     : https://prove2.me/submissions/6b218712-5bbc-4d37-bd92-ab048e5a36d1

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_a4.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ScaledBaseChangeFibreSectionCalculus
import Definitions.hex_f6.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArc
import Definitions.hex_45.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LieImgIffIsLieComb
import Definitions.hex_9d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueThetaOf
import Definitions.hex_b7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcFrameChangeByConstants
import Theorems.hex_92.hex_a2.Thm_GlobalTheory_ArcQ_FrLin_dual_alg
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_67.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_Chart_comb_baseChange
import Theorems.hex_00.hex_b0.Thm_ReciprocityTheory_ChartRestriction_G_Chart_comb_push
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
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.FrLin
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l}
namespace GlobalTheory.ArcQ.FrLin
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (io : R →+* S) {x : Sp S ⟶ Xo.X} {G : SAB H (Sp S)}
    {t : SAB H (Sp R)} (m1 : SABMap G Xo.univ.t x) (m2 : SABMap G t (spMap io)) {n : ℕ} (cf : Fin n → R)
    (v : Fin n → (epsR R ⟶ t.G)) (w : epsR R ⟶ t.G) (hw : IsLieComb cf v w) (q : Fin n → (epsR S ⟶ G.G))
    (hq : ∀ i, (q i).left ≫ m2.φ = spMap (dualMap io) ≫ (v i).left)
    (u : Sp (DualNumber S) ⟶ Xo.univ.t.G.left) (hu : IsCombAt x (fun i => (q i).left ≫ m1.φ) (fun i => io (cf i)) u) :
    ∃ u' : Sp (DualNumber S) ⟶ G.G.left, u' ≫ m1.φ = u ∧ u' ≫ m2.φ = spMap (dualMap io) ≫ w.left ∧
      u' ≫ G.G.hom = spMap (algebraMap S (DualNumber S)) := by
  have wb : w.left ≫ t.G.hom = spMap (algebraMap R (DualNumber R)) := Over.w w
  have cond : (spMap (dualMap io) ≫ w.left) ≫ t.G.hom = spMap (algebraMap S (DualNumber S)) ≫ spMap io := by
    rw [Category.assoc, wb, dual_alg]
  let w' : epsR S ⟶ G.G := Over.homMk (m2.cart.1.lift _ _ cond) (m2.cart.1.lift_snd _ _ cond)
  have hw' : w'.left ≫ m2.φ = spMap (dualMap io) ≫ w.left := m2.cart.1.lift_fst _ _ cond
  have hc : IsLieComb (fun i => io (cf i)) q w' := Chart.comb_baseChange io m2.cart hw hq hw'
  obtain ⟨p, hp, hpp⟩ := (Chart.comb_push m1.cart _ _ _).1 hc
  obtain ⟨p', hp', hpp'⟩ := hu
  obtain rfl : p = p' := funext fun i => Over.OverMorphism.ext ((hp i).trans (hp' i).symm)
  exact ⟨w'.left, hpp.symm.trans hpp', hw', Over.w w'⟩
end GlobalTheory.ArcQ.FrLin
