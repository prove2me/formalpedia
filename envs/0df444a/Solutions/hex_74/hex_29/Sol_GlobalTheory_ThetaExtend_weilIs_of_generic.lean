-- Prove2me | solution 1 for GlobalTheory.ThetaExtend.weilIs_of_generic
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:34:00.751396+00:00
-- url     : https://prove2.me/submissions/06f1ed87-9bc8-49c3-a53f-2a10fa6e6858

import Mathlib
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_18.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemePullback
import Definitions.hex_3c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsIffOfIsGrpPullbackComm
import Definitions.hex_7b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymplecticTorsionSystemIsGeometricBasis
import Definitions.hex_51.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsWeilIsRoot
import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGenOfGenericFibre
import Definitions.hex_4e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LocZeroTranslDiffComp
import Definitions.hex_8a.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AbelianSchemeHomExtendsDedekindOfIsGrpPullbackAl
import Definitions.hex_cf.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUniqueHomExtensionSemiAbelian
import Definitions.hex_5a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelExtensionOverDvr
import Theorems.hex_b1.hex_ca.Thm_GlobalTheory_CommPairing_weilIs_pull
import Theorems.hex_ab.hex_8c.Thm_GlobalTheory_CommutatorPairing_weilIs_unique
import Theorems.hex_eb.hex_de.Thm_GlobalTheory_weilIs_iff_of_isGrpPullback_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.ThetaExtend
open GlobalTheory.CechPic GlobalTheory.TripleProd GlobalTheory.ThetaObjPull
variable {V K : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K] [Algebra V K] [IsFractionRing V K]
  {A : Over (Sp V)} [GrpObj A]
theorem solution (hL : Out.Laws) (P : Out.PolAV (Sp V)) (Q : Out.PolAV (Sp K)) {ψ : Q.A.left ⟶ P.A.left}
    (gp : IsGrpPullback Q.A P.A (spMap (algebraMap V K)) ψ) (i : LBIso Q.L (P.L.pull ψ)) {k : ℕ}
    {x y : Out.baseOver (Sp V) ⟶ P.A} (hx : x ^ k = 1) (hy : y ^ k = 1) {x' y' : Out.baseOver (Sp K) ⟶ Q.A}
    (ex : x'.left ≫ ψ = spMap (algebraMap V K) ≫ x.left) (ey : y'.left ≫ ψ = spMap (algebraMap V K) ≫ y.left)
    (c : Γ(Sp V, ⊤)ˣ)
    (h : Out.WeilIs Q.A Q.L k x' y' (Units.map (spMap (algebraMap V K)).appTop.hom.toMonoidHom c)) :
    Out.WeilIs P.A P.L k x y c := by
  have := P.isAb.comm
  obtain ⟨d, hd, -⟩ := (hL.weil _ P k (Out.baseOver (Sp V))).1 x y hx hy
  have h₁ := CommPairing.weilIs_pull hL.globalFns P.isAb P.isLB (toBase (spMap (algebraMap V K))) hd
  have h₂ := (weilIs_iff_of_isGrpPullback_comm _ _ _ _ _ _ _ _ P.isLB Q.isLB gp i (Out.baseOver (Sp K)) k x' y'
    (toBase _ ≫ x) (toBase _ ≫ y) _ ex.symm ey.symm).1 h
  have e := congrArg Units.val (CommutatorPairing.weilIs_unique hL.globalFns P.isAb P.isLB h₁ h₂)
  have inj : Function.Injective (spMap (algebraMap V K)).appTop.hom := by
    have n := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap V K))
    intro a b hab
    have ha := congrArg (fun q => q.hom a) n
    have hb := congrArg (fun q => q.hom b) n
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at ha hb
    refine (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of V)).hom).1
      (IsFractionRing.injective V K (ha.symm.trans (Eq.trans ?_ hb)))
    exact congrArg _ hab
  have : d = c := Units.ext (inj e)
  exact this ▸ hd
