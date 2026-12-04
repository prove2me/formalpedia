-- Prove2me | solution 1 for GlobalTheory.ZH.PreModel.pre_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:23:58.37556+00:00
-- url     : https://prove2.me/submissions/014f933e-6233-4f7a-bceb-5cecab838ef5

import Mathlib
import Definitions.hex_a8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LocTheta
import Definitions.hex_bf.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCoreOfIsAbelianScheme
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_bd.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfLocalOnBase
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ValRPullbackTwistingSheafTransition
import Definitions.hex_bc.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsFractionRingR
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.PreModel
open ReciprocityTheory.ChartRestriction.G.Out Classical GlobalTheory.Points GlobalTheory.TuplePoint
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
namespace GlobalTheory.ZH.PreModel
theorem _root_.solution {S : ThetaSys o Ω} (ρ : S.Real) (c : CubicalStr ρ.P.A ⟨ρ.P.L, ρ.rig, ρ.P.isLB, ρ.rig_gen⟩) :
    (pre ρ c).Sec ∧ abLocus (pre ρ c).G = Set.univ ∧
      ∀ W : (affModel S).Z.Opens, IsProper (pullback.snd (pre ρ c).G.hom W.ι) := by
  have hp : IsProper (pre ρ c).G.hom := ρ.P.isAb.proper
  refine ⟨fun z a _ => ⟨⊤, (⊤ : (Sp S.R).Opens).ι ≫ (ρ.pt a).left, trivial, ?_, fun x x' hx _ h => ?_⟩,
    Set.eq_univ_of_forall fun z K _ _ t _ => inferInstance, fun W => inferInstance⟩
  · have h : (ρ.pt a).left ≫ ρ.P.A.hom = 𝟙 _ := Over.w (ρ.pt a)
    show ((⊤ : (Sp S.R).Opens).ι ≫ (ρ.pt a).left) ≫ ρ.P.A.hom = _
    exact (Category.assoc _ _ _).trans ((congrArg ((⊤ : (Sp S.R).Opens).ι ≫ ·) h).trans (Category.comp_id _))
  · refine Eq.trans ?_ h.symm
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (ρ.pt a).left) hx)
end GlobalTheory.ZH.PreModel
