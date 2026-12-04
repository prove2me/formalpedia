-- Prove2me | solution 1 for GlobalTheory.ShortSpanCompare.rule_triv_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:49:13.373006+00:00
-- url     : https://prove2.me/submissions/1272bb08-4070-4f41-96b4-e13117de8812

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_36.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_StandardFourierShortSpan
import Definitions.hex_e5.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MultAddMultConjugate
import Definitions.hex_ca.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPowLeHalfPart
import Definitions.hex_74.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricLiftsOfFrames
import Definitions.hex_eb.hex_88.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmAMemSpanShort
import Definitions.hex_e3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NoCommonZeroIffOfSec
import Definitions.hex_5a.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ShortSpanUnitOfExactValues
import Theorems.hex_ea.hex_2d.Thm_GlobalTheory_ShortSpanCompare_liesOver_triv
import Theorems.hex_10.hex_1a.Thm_GlobalTheory_ShortSpanCompare_harmLat_std
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_8c.hex_13.Thm_GlobalTheory_Frames_frMapUniq_refl
import Theorems.hex_15.hex_6c.Thm_GlobalTheory_GenusLatCompare_harmL_eq
import Theorems.hex_48.hex_60.Thm_GlobalTheory_GenusLatCompare_levOK_iff
import Theorems.hex_45.hex_c2.Thm_GlobalTheory_GenusLatCompare_trivAt_iff
import Theorems.hex_1c.hex_d7.Thm_GlobalTheory_IndefiniteRowSideFullHecke_AdmissibleHarmonicLattice_std_stdAt
import Theorems.hex_6b.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DeltaDatumCombinedCoefficient_phiDelta_triv
import Theorems.hex_11.hex_2b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RamifiedCoverPairIsomorphism_std_mem_reps
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_70.hex_b4.Thm_GlobalTheory_LevelCoverCompare_fnAt_one
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9e.hex_0d.Thm_GlobalTheory_ShortDatumEq_cls_surjective
import Theorems.hex_cb.hex_20.Thm_GlobalTheory_ShortValueCompare_normCoef_x0Dat
import Theorems.hex_5b.hex_71.Thm_GlobalTheory_ShortValueCompare_thVal_iff
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key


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
open GlobalTheory GlobalTheory.ShortSpanCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleHarmonicLattice GlobalTheory.IndefiniteRowSideFullHecke.ReflexNormIndexIdeal GlobalTheory.IndefiniteRowSideFullHecke.NormFactorThetaValue GlobalTheory.IndefiniteRowSideFullHecke.DeltaDatumCombinedCoefficient GlobalTheory.IndefiniteRowSideFullHecke.StandardFourierShortSpan
open GlobalTheory.IndefiniteRowSideFullHecke.LevelSpanSeparation hiding zetaM
open GlobalTheory.IndefiniteRowSideFullHecke.RamifiedCoverPairIsomorphism hiding IsShortRule shortGen ShortInCusp
open GlobalTheory.GenusLatCompare GlobalTheory.LevelCoverCompare GlobalTheory.ShortDatumEq GlobalTheory.ShortValueCompare GlobalTheory.TransferCompare
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
variable (Xo c) (nab : NabV Xo c)
variable {Xo c nab}
namespace GlobalTheory.ShortSpanCompare
theorem _root_.solution {n N : ℕ} {β : c.F} {a : (E →+* ℂ) × ℕ → ℕ} {P : MvPolynomial (LtN Dw n) c.F}
    (hN : (Lat.std E n).Admissible l.M N) (hβ : β ≠ 0) (hP : P ∈ harmA c a n) (x0 : Fin n → Dw.La) (f : Rul Xo c) :
    RamifiedCoverPairIsomorphism.IsShortRule (DeltaDatum.triv Xo c nab) (Lat.std E n) N β (-cls l x0) a P f ↔
      ∀ (p : TRing c.F) (y : FrPt Xo c p.R) (S : Type) [CommRing S] [Algebra c.F S] (φ : p.R →ₐ[c.F] S)
        (z : FrPt Xo c S), FrMap φ y z → ShortValAt Xo c nab (x0Dat c x0) ⟨stdLat E n⟩ β N P z (φ (f p y)) := by
  have key : ∀ (S : Type) [CommRing S] [i : Algebra c.F S] (z : FrPt Xo c S) (v : S),
      @CoverVal _ _ _ _ _ _ _ _ _ _ (DeltaDatum.triv Xo c nab) S _ i z n (Lat.std E n) N β (-cls l x0) a P v ↔
        ShortValAt Xo c nab (x0Dat c x0) ⟨stdLat E n⟩ β N P z v := by
    intro S _ _ z v
    have e1 : (DeltaDatum.triv Xo c nab).combinedCoeff (-cls l x0) = normCoef c (x0Dat c x0) := by
      rw [normCoef_x0Dat]
      refine congrArg (fourier c) (funext fun x => ?_)
      refine (congrArg _ (phiDelta_triv _ _ x)).trans ((_root_.mul_one _).trans ?_)
      obtain ⟨x, rfl⟩ := cls_surjective l n x
      rfl
    have e2 : MvPolynomial.map (DeltaDatum.triv Xo c nab).cov.incl P = P := MvPolynomial.map_id P
    unfold CoverVal
    rw [e1, e2]
    refine (thVal_iff Xo c nab z (Lat.std E n) N β (x0Dat c x0) a P v).trans ⟨fun h => h.2.2, fun h => ⟨⟨(std_mem_reps
      (DeltaDatum.triv Xo c nab) n 1).1, (trivAt_iff _ _).2 (std_stdAt _), hβ, ?_⟩, (levOK_iff _ _ _).2 hN, h⟩⟩
    rwa [harmL_eq, harmLat_std]
  refine forall_congr' fun p => forall_congr' fun y => ⟨fun h S _ i φ z hz => ?_, fun h => ⟨?_, ?_⟩⟩
  · obtain ⟨v, hv, e⟩ := @h.2 S _ i φ.toRingHom z ((liesOver_triv φ y z).2 hz)
    have e' : φ (f p y) = v := e.trans ((congrArg (v * ·) (fnAt_one _)).trans (_root_.mul_one v))
    exact e' ▸ (key S z v).1 hv
  · exact ⟨p.R, _, (inferInstance : Algebra c.F p.R), RingHom.id _, y,
      RingHom.FaithfullyFlat.of_bijective Function.bijective_id,
      (liesOver_triv (AlgHom.id c.F p.R) y y).2 (GlobalTheory.Frames.frMapUniq_refl y)⟩
  · intro S _ i φ z hz
    letI : Algebra c.F S := i
    let φ' : p.R →ₐ[c.F] S := { φ with commutes' := fun x => RingHom.congr_fun hz.1 x }
    exact ⟨_, (key S z _).2 (h S φ' z ((liesOver_triv φ' y z).1 hz)),
      ((congrArg (_ * ·) (fnAt_one _)).trans (_root_.mul_one _)).symm⟩
end GlobalTheory.ShortSpanCompare
