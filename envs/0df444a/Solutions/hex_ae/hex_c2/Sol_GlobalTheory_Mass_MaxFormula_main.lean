-- Prove2me | solution 1 for GlobalTheory.Mass.MaxFormula.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T17:37:17.754923+00:00
-- url     : https://prove2.me/submissions/61149505-03ea-4abc-8f17-4ca64316ab6f

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_91.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MaximalHermitianLatticeLocalStructureDiscriminan
import Definitions.hex_b8.hex_6c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SiegelMassRatioOfLI
import Definitions.hex_df.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_AlphaDiscriminantHolds
import Definitions.hex_04.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_JordanSplittingExists
import Definitions.hex_cb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_JordanExponentsMaximalHermitianLatticeBadPrimeStatement
import Definitions.hex_6d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscriminantModuleIsometriesEqNormOneResiduesStatement
import Definitions.hex_b5.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BinaryHermitianRepresents
import Definitions.hex_dd.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MaximalHermitianLatticeMassRatio
import Theorems.hex_e0.hex_8f.Thm_GlobalTheory_Mass_MaxFormula_lamG_eq_lamMax
import Theorems.hex_d3.hex_1e.Thm_Formalism_HermitianLattices_Ext_L3_exists_fixF
import Theorems.hex_11.hex_e1.Thm_Formalism_HermitianLattices_Ext_L3_liStat
import Theorems.hex_06.hex_e1.Thm_Formalism_HermitianLattices_Ext_L3_massConst_all
import Theorems.hex_07.hex_37.Thm_GlobalTheory_Mass_binary_hermitian_represents


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.Mass Formalism.HermitianLatticesTheory Formalism.HermitianLattices.Ext.L3 Formalism.L2.SG.Pf.Cnt
open scoped Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.MaxFormula
variable {K F V : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.Mass.MaxFormula
theorem _root_.solution : MaxMass := by
  intro K _ _ _ hK n hn
  obtain ⟨F, _, _, _, hF⟩ := exists_fixF K hK
  obtain ⟨c₁, -, hall⟩ := massConst_all binary_hermitian_represents liStat hK hF
  refine ⟨c₁ * ∏ j ∈ Finset.Icc 2 n, massRatioRightSide K j, fun V _ _ _ _ _ h hs hp hr M hM => ?_⟩
  have hd : IsTotPosDef h := fun x hx φ => hp φ x hx
  rw [hall n hn V h M hs hd hr hM.1.1 hM.1.2, lamG_eq_lamMax hK hF hs hd hM]
end GlobalTheory.Mass.MaxFormula
