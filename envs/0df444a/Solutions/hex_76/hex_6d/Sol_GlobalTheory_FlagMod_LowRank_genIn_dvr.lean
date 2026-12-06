-- Prove2me | solution 1 for GlobalTheory.FlagMod.LowRank.genIn_dvr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T20:48:00.551354+00:00
-- url     : https://prove2.me/submissions/7076e6cb-053b-421b-a953-ec882ddfd4ab

import Mathlib
import Definitions.hex_d7.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnitaryWeightExponentVectorSignatureWeightMuZero
import Definitions.hex_36.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsRingHomOfIsLieComb
import Definitions.hex_a8.hex_db.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FinrankEqOfExistsUniqueComb
import Definitions.hex_39.hex_83.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsEigenProjectorRingOfIntegers
import Definitions.hex_3b.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsOpenImmersionOfSurj
import Definitions.hex_6b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelField
import Theorems.hex_8a.hex_68.Thm_GlobalTheory_FlagMod_LowRank_genIn_of
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_0f.hex_3e.Thm_GlobalTheory_Reg_ChartOpens_moduli_basicOpens
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagMod GlobalTheory.FlagMod.LowRank
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.FlagMod.LowRank
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O c.F]
    [IsFractionRing O c.F] (Y : Model Xo c (algebraMap O c.F)) : GenIn Y := genIn_of fun M L _ f hi => by
  obtain ⟨α, es, -, -, hinj, ⟨e, he⟩, hes, hop, -⟩ := GlobalTheory.Reg.ChartOpens.moduli_basicOpens E H Dw l Xo c O Y M
  have hi' : Function.Injective (f.comp α) := hi.comp hinj
  let A : Algebra c.F L := (IsFractionRing.lift hi').toAlgebra
  obtain ⟨y, h1, h2⟩ := (hop e he L f (RingHom.ext fun o => (IsFractionRing.lift_algebraMap hi' o).symm)
    (IsUnit.mk0 _ ((map_ne_zero_iff _ hi).2 (hes e he)))).1
  exact ⟨A, y, h1, h2⟩
end GlobalTheory.FlagMod.LowRank
