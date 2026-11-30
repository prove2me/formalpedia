-- Prove2me | solution 1 for GlobalTheory.ThetaCoord.isActOf_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:06:01.205047+00:00
-- url     : https://prove2.me/submissions/3fcdd921-f07b-4546-9b20-8cc8fec7d34d

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_bd.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfLocalOnBase
import Definitions.hex_af.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsCommVOfLe
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SymmetricLiftOddOrderExistsUnique
import Definitions.hex_a3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ThetaGrpActsLinearly
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_65.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SpanEqTopOfFunctionals
import Definitions.hex_7f.hex_70.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ExistsGeneratorOfIsField
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Theorems.hex_eb.hex_2a.Thm_GlobalTheory_ThetaCoord_lift_translT
import Theorems.hex_73.hex_41.Thm_GlobalTheory_ThetaCoord_exists_symLift_mulPull
import Theorems.hex_50.hex_9f.Thm_GlobalTheory_ThetaCoord_sv_mulPull
import Theorems.hex_1a.hex_7c.Thm_GlobalTheory_ThetaCoord_exists_symLift_one
import Theorems.hex_b5.hex_b0.Thm_GlobalTheory_CommutatorPairing_lift_translT
import Theorems.hex_37.hex_c6.Thm_GlobalTheory_SymLiftOdd_id_eq_lift
import Theorems.hex_73.hex_2b.Thm_GlobalTheory_SymLiftOdd_lift_translT
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_SymLiftOdd_symLift_unique
import Theorems.hex_f5.hex_d6.Thm_GlobalTheory_VVRank_isTwistPull_of_sv
import Theorems.hex_04.hex_91.Thm_GlobalTheory_WeilMul_lift_translT
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr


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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaCoord
open CommPairing GlobalLift VVRank
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {T T' : Over S} {k : ℤ}
namespace GlobalTheory.ThetaCoord
theorem _root_.solution (hG : GlobalFnsSt) (hA : IsAbelianScheme A) (hL : L.IsLB) {a b : ℤ} {m q : ℕ} (hq : Odd q)
    {ν : LB.Gen (negLB A L b T)} (hν : ν.IsGen)
    {α : LB.Gen (LB.LinComb L (K := Fin 2) ![(snd T A).left, (snd T A ^ m).left] ![a, -b])} (hα : α.IsGen)
    {th : LB.Sec (LPow A L b T)} {s : LB.Sec (LPow A L a T)}
    (hs : IsTwistPull A L (mulT A T m) (snd T A ^ m) (lift_snd _ _) a b α th s)
    {y : T ⟶ A} (hm : y ^ m = 1) (hy : y ^ q = 1) {θ : ThetaGrp A L a T} (H : SymLift A L a q y θ) :
    IsActOf A L a θ s s := by
  have := hA.comm
  obtain ⟨o, ho, vo⟩ := exists_symLift_one hL hν q
  obtain ⟨θ', H', v⟩ := exists_symLift_mulPull hA hL dvd_rfl hα hy (hm ▸ ho)
  have hc := SymLiftOdd.symLift_unique hG hA hL hq θ θ' H H'
  refine isTwistPull_of_sv A hL θ.isGen fun z J hJ => ?_
  have e : tval θ (lift (fst T A) (snd T A)).left z J = tval θ' (lift (fst T A) (snd T A)).left z J :=
    val_corr hJ hc _
  rw [v _ _ z J hJ, vo _ _ z J hJ] at e
  rw [SymLiftOdd.id_eq_lift, lift_translT, sv_mulPull hs _ hJ, sv_mulPull hs _ hJ, mul_pow, ← MonObj.comp_pow]
  refine Eq.trans ?_ (congrArg (fun u : ((T ⊗ A).left.presheaf.stalk z)ˣ => u.val * _) e.symm)
  rw [H.pt_eq, hm, MonObj.comp_one, _root_.one_mul, _root_.mul_one, Units.val_mul, _root_.mul_assoc,
    Units.inv_mul_cancel_left]
end GlobalTheory.ThetaCoord
