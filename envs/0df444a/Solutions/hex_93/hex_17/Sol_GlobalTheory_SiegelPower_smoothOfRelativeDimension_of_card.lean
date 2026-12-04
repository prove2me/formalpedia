-- Prove2me | solution 1 for GlobalTheory.SiegelPower.smoothOfRelativeDimension_of_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:31:29.545605+00:00
-- url     : https://prove2.me/submissions/75b0cbfb-1637-4191-8b90-5afd66132409

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_e7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaOfTranslDiff
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_af.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsCommVOfLe
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitution
import Definitions.hex_2c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BiadditiveOfTrivAxesStatement
import Definitions.hex_38.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleFormBundlePowerOfPosDefStatement
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_02.hex_84.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaObjectEighthPowerPrincipalSiegel
import Theorems.hex_8d.hex_80.Thm_GlobalTheory_PolBaseChange_lbIso_refl
import Theorems.hex_bf.hex_67.Thm_GlobalTheory_PolBaseChange_rigidified_pull
import Theorems.hex_df.hex_26.Thm_GlobalTheory_PolBaseChange_sym_pull
import Theorems.hex_6c.hex_b3.Thm_GlobalTheory_lbIso_refl
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_94.hex_cd.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_amplePt
import Theorems.hex_ce.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_dim_of_preconnected
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_27.hex_f0.Thm_ReciprocityTheory_ChartRestriction_G_H1_dim_base
import Theorems.hex_bb.hex_4d.Thm_ReciprocityTheory_ChartRestriction_G_H1_exists_dim
import Theorems.hex_3b.hex_33.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_isAb_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.SiegelPower
open GlobalTheory.CechPic GlobalTheory.CommutatorPairing
namespace GlobalTheory.SiegelPower
theorem _root_.solution (hM : Out.MulNSt) {S : Scheme.{0}} (G : Over S) [GrpObj G]
    (hG : IsAbelianScheme G) {L : LB G.left} (hL : L.IsLB) (rigid : Out.Rigidified G L) (sym : Out.Sym G L)
    (ample : Out.RelAmple G L) (ktriv : Out.KTriv G L) {n g : ℕ} (hn : 2 ≤ n)
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (x : Sp K ⟶ S),
      (n : K) ≠ 0 ∧ Nat.card {y : Over.mk x ⟶ G // y ^ n = 1} = n ^ (2 * g)) :
    SmoothOfRelativeDimension g G.hom := by
  have := hG.smooth
  have := hG.geomConnected
  choose m W hW hd using H1.exists_dim G.hom
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension g) := HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_iSup_eq_top W
    (top_le_iff.1 fun y _ => TopologicalSpace.Opens.mem_iSup.2 ⟨y, hW y⟩) fun y => ?_
  let κ := S.residueField (G.hom y)
  let k := AlgebraicClosure κ
  let x : Sp k ⟶ S := spMap (algebraMap κ k) ≫ S.fromSpecResidueField (G.hom y)
  have hq := isGrpPullback_pullback G x
  have hp := hq.1
  obtain ⟨y', hy', -⟩ := Scheme.exists_preimage_of_isPullback hp y (default : PrimeSpectrum k)
    (Scheme.fromSpecResidueField_apply _ _).symm
  have hab := Out.TLinPf.isAb_pullback x G hG
  have := hab.smooth
  have : ConnectedSpace ((Over.pullback x).obj G).left :=
    GeometricallyConnected.geometrically_connectedSpace (f := G.hom) x _ _ hp
  obtain ⟨d, hd'⟩ := exists_dim_of_preconnected ((Over.pullback x).obj G).hom y'
  have hL' := pull_isLB hL (pullback.fst G.hom x)
  obtain ⟨h₁, h₂⟩ := amplePt S k x G _ _ hq L _ hL hL' (PolBaseChange.lbIso_refl hL') ample ktriv
  let P : Out.PolAV (Sp k) :=
    { A := (Over.pullback x).obj G, isAb := hab, g := d, smoothDim := hd', L := L.pull (pullback.fst G.hom x)
      isLB := hL', rigid := PolBaseChange.rigidified_pull hq rigid, sym := PolBaseChange.sym_pull hq sym
      ample := h₁, ktriv := h₂ }
  obtain ⟨h₃, h₄⟩ := h k (𝟙 _ ≫ x)
  have h₅ := (hM _ P n (by omega)).2.2.2.2 k (𝟙 _) h₃
  have hb : Function.Bijective (pushHom hq (Over.mk (𝟙 _))) := by
    refine ⟨fun a b e => Over.OverMorphism.ext (hp.hom_ext (congrArg (fun q => q.left) e) (by rw [Over.w, Over.w])),
      fun a => ⟨Over.homMk (hp.lift a.left (𝟙 _) (Over.w a)) (hp.lift_snd _ _ _),
        Over.OverMorphism.ext (hp.lift_fst _ _ _)⟩⟩
  let e := MulEquiv.ofBijective _ hb
  have h₆ : n ^ (2 * d) = n ^ (2 * g) := by
    refine h₅.symm.trans (Eq.trans (Nat.card_congr (e.toEquiv.subtypeEquiv fun a => ?_)) h₄)
    exact ((map_eq_one_iff e e.injective).symm.trans (by rw [map_pow]; rfl))
  have h₇ : d = g := by
    have := Nat.pow_right_injective hn h₆
    omega
  rw [← h₇, ← H1.dim_base hp (hd y) hd' y' (by rw [hy']; exact hW y)]
  exact hd y
end GlobalTheory.SiegelPower
