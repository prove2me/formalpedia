-- Prove2me | solution 1 for GlobalTheory.SiegelOfTheta.weilIs_bilin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:41:00.352547+00:00
-- url     : https://prove2.me/submissions/b343f614-f7f2-4e4b-97f2-f89e14433b59

import Mathlib
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_bd.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfLocalOnBase
import Definitions.hex_9c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_MulPullOfCubeOfSymm
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_af.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsCommVOfLe
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenMovePow
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_60.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RigidifiedOfChart
import Definitions.hex_13.hex_de.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymplecticFormBasisChange
import Theorems.hex_34.hex_f9.Thm_GlobalTheory_SiegelOfTheta_rel_bilin
import Theorems.hex_d1.hex_a0.Thm_GlobalTheory_SiegelOfTheta_exists_theta_one
import Theorems.hex_68.hex_23.Thm_GlobalTheory_SiegelOfTheta_weilIs_one
import Theorems.hex_b4.hex_ee.Thm_GlobalTheory_CommPairing_weilIs_symm
import Theorems.hex_f8.hex_11.Thm_GlobalTheory_weilIs_mul_left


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
open GlobalTheory GlobalTheory.SiegelOfTheta
open GlobalTheory.CechPic
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L M : LB A.left}
namespace GlobalTheory.SiegelOfTheta
theorem _root_.solution (hG : Out.GlobalFnsSt) (P : Out.PolAV S) [IsCommMonObj P.A] {k : ℕ} (hk : 1 ≤ k) {T : Over S}
    {z : Γ(T.left, ⊤)ˣ} (hz : z ^ k = 1) {I : Type} [Fintype I] (p : I → (T ⟶ P.A)) (hp : ∀ i, p i ^ k = 1)
    (ω : I → I → ℤ) (h : ∀ i j, Out.WeilIs P.A P.L k (p i) (p j) (z ^ ω i j)) (a b : I → ℤ) :
    Out.WeilIs P.A P.L k (∏ i, p i ^ a i) (∏ j, p j ^ b j) (z ^ ∑ i, ∑ j, a i * b j * ω i j) :=
  rel_bilin (fun (x y : T ⟶ P.A) c => Out.WeilIs P.A P.L k x y c)
    (weilIs_one hG P k fun p => ⟨⊤, trivial, by rw [MonObj.comp_one]; exact exists_theta_one P.isLB _ _⟩)
    (fun x y c H => weilIs_one hG P k fun q => by
      obtain ⟨V, hV, ⟨-, θ, -, H'⟩, -⟩ := H q
      exact ⟨V, hV, θ, H'⟩)
    (fun x x' y c c' => weilIs_mul_left hG S P k T x x' y c c')
    (fun _ _ _ H => CommPairing.weilIs_symm P.isLB H) hk hz p hp ω h a b
end GlobalTheory.SiegelOfTheta
