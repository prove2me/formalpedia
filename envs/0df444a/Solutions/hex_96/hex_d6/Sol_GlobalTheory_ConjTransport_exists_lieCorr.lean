-- Prove2me | solution 1 for GlobalTheory.ConjTransport.exists_lieCorr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:31:55.814094+00:00
-- url     : https://prove2.me/submissions/302d540b-de24-4784-9fb9-a7ba75509fd8

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieImageCorrespondence
import Definitions.hex_52.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsValLineLogNormAtIffEmbedding
import Definitions.hex_78.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubsingletonPrimeSpectrum
import Definitions.hex_ec.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeSpectrumDualEq
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_30.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ESecCompOfIsGrpPullback
import Definitions.hex_28.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexPointGaloisConjugate
import Theorems.hex_58.hex_fa.Thm_GlobalTheory_ConjTransport_exists_corr_symm
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_f7.hex_ed.Thm_GlobalTheory_CommonField_Curve_isTangent
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LieLiftsTangentReduction_IsGtTangent_isTangent
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_d1.hex_92.Thm_GlobalTheory_IsVecOver_isTangent
import Theorems.hex_e8.hex_d6.Thm_GlobalTheory_RealMult_Obj_lieCorr_of_isLieImage
import Theorems.hex_30.hex_34.Thm_GlobalTheory_ZH_AbelianPart_ab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (upIdele IsLatOf)
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConjTransport
namespace GlobalTheory.ConjTransport
theorem _root_.solution (hD : GlobalTheory.Published.AbelianDeRham) {F : Type} [Field F] [NumberField F] {𝔠 : FracId F}
    (g : ℂ ≃+* ℂ) {X X' : Obj F 𝔠 (Sp ℂ)} {p : X'.A.left ⟶ X.A.left}
    (hX : X'.IsPullBy X (spMap (g : ℂ →+* ℂ)) p) (v' : X'.Lie) :
    ∃ v : X.Lie, Obj.LieCorr (g : ℂ →+* ℂ) p v v' := by
  have m := grpMor_of_pull (g : ℂ →+* ℂ) hX.grp
  have hE := (hD.2.1 ℂ X.A _ X.ab X.dim).1
  have hE' := (hD.2.1 ℂ X'.A _ X'.ab X'.dim).1
  obtain ⟨h', hh'⟩ := hE'.2 v'.hom v'.isTangent
  obtain ⟨h, hc⟩ := exists_corr_symm g m h'
  obtain ⟨v₀, hv₀, -⟩ := hE.1 h
  exact ⟨Serre.Lie.mk X.rm v₀ hv₀.1, Obj.lieCorr_of_isLieImage hD _ hX m hc hv₀ hh'⟩
end GlobalTheory.ConjTransport
