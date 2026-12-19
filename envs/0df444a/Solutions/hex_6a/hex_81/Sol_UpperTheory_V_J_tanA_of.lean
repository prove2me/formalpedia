-- Prove2me | solution 1 for UpperTheory.V.J.tanA_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T18:28:30.409909+00:00
-- url     : https://prove2.me/submissions/92261230-39a2-4494-b58d-177edd6ea0a5

import Definitions.hex_04.hex_9f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_LinkedUnlOf
import Definitions.hex_69.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_BoxUnit
import Definitions.hex_71.hex_f6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_LinkOf
import Definitions.hex_bc.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_FiniteCocyclesOfFiniteH1
import Definitions.hex_5c.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_LeOf2
import Definitions.hex_dc.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_TanAOf
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_7c.hex_32.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_cw
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_fd.hex_fd.Thm_Formalism_L2_Col_CharT_WeilTied_ok
import Theorems.hex_d0.hex_09.Thm_Formalism_L2_GlobalTheoryTheory_Arith_Lev_DGamLcm_ok
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_7d.hex_8b.Thm_Formalism_MainNotions_Proposition5Numerics_atl
import Theorems.hex_a9.hex_18.Thm_Formalism_MainNotions_S_TieN_JtOrbOKN_ok
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_88.hex_4b.Thm_PI_LocMassTypW_SD_ext
import Theorems.hex_94.hex_d6.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_32.hex_ff.Thm_UpperTheory_V_Z_J_gwlOf
import Theorems.hex_24.hex_7c.Thm_UpperTheory_V_Z_J_leOf2
import Theorems.hex_89.hex_3f.Thm_UpperTheory_V_Z_J_linkOf
import Theorems.hex_04.hex_a9.Thm_UpperTheory_V_Z_J_tan


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
attribute [-instance] UpperTheory.V.Pr.IsCD.toIsDomain UpperTheory.V.Pr.IsCD.toIsDiscreteValuationRing
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp IsLocalRing UpperTheory.V UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Base UpperTheory.V.Af UpperTheory.V.Alg
open UpperTheory.V.W UpperTheory.V.Pr UpperTheory.V.Z.J
open UpperTheory UpperTheory.V UpperTheory.V.J
namespace UpperTheory.V.J
theorem _root_.solution (hP : GC.Hypotheses₂) (hD : DegEq) (hU : UnitOfP) : TanA := by
  intro Ω _ _ _ l _ ι c _ N _ e ψ η σ g₁ B M hL L _ _ _ _ _ Φ k c₁ _ f R ξ r hr _ hI v hc i j hij
  obtain ⟨i', hu⟩ := hU Ω l ι c N e ψ η σ g₁ B M hL L Φ k c₁ f R ξ r hr hI v hc i j hij
  obtain ⟨cw, hcw, S, K, π, ι', A, pl, e', cc, hF⟩ := linkOf Ω l c.O η _ σ g₁ B M hL.atl L Φ k _ f R.C₀ R.ok
    (hD Ω l ι c N e ψ η σ g₁ B M hL L Φ k v).1
  obtain ⟨δ, hδ, δ', hδ', hi⟩ := Z.J.tan l c₁.O (Φ.ext f) R.C₀ R.ok R.T.lne cw hcw
    (gwlOf hP l _ _ _ Ω S K π ι' A pl e' cc hF) (fun w => leOf2 hP l _ { Φ.ext f with cw := cw } _ Ω S K π ι' A pl e' cc hF w) R.S ξ v i' hu
  exact ⟨δ, hδ.1, δ', hδ'.1, hδ.2, hδ'.2, hi⟩
end UpperTheory.V.J
