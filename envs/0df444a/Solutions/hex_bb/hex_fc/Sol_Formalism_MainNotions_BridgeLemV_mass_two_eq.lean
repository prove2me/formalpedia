-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemV.mass_two_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:39:02.115142+00:00
-- url     : https://prove2.me/submissions/20b13348-45bf-478e-be5f-084c43c44665

import Definitions.hex_fc.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemVN
import Definitions.hex_8e.hex_62.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemVL
import Definitions.hex_b8.hex_6c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SiegelMassRatioOfLI
import Definitions.hex_27.hex_55.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_CovolumeIntegerLatticeEq
import Definitions.hex_c9.hex_07.Def_Formalism_FlagUnipotentLattices_ArithmeticIdentityEntries
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_9b.hex_2b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemV
import Theorems.hex_c1.hex_92.Thm_Formalism_MainNotions_BridgeLemV_std_form_eq
import Theorems.hex_79.hex_9a.Thm_Formalism_MainNotions_BridgeLemV_std_lattice_eq
import Theorems.hex_d3.hex_1e.Thm_Formalism_HermitianLattices_Ext_L3_exists_fixF
import Theorems.hex_22.hex_08.Thm_Formalism_HermitianLattices_Ext_L3_finiteDimensional_of_ortho
import Theorems.hex_d6.hex_fb.Thm_Formalism_HermitianLattices_Ext_L3_finrank_of_ortho
import Theorems.hex_ac.hex_86.Thm_Formalism_HermitianLattices_Ext_L3_hermRepUnram
import Theorems.hex_c3.hex_98.Thm_Formalism_HermitianLattices_Ext_L3_isIntegralLat_of_ortho
import Theorems.hex_f1.hex_8f.Thm_Formalism_HermitianLattices_Ext_L3_isLattice_of_ortho
import Theorems.hex_80.hex_f6.Thm_Formalism_HermitianLattices_Ext_L3_isTotPosDef_of_ortho
import Theorems.hex_06.hex_14.Thm_Formalism_HermitianLattices_Ext_L3_lamG_eq_one_of_ortho
import Theorems.hex_11.hex_e1.Thm_Formalism_HermitianLattices_Ext_L3_liStat
import Theorems.hex_06.hex_e1.Thm_Formalism_HermitianLattices_Ext_L3_massConst_all
import Theorems.hex_fa.hex_fc.Thm_Formalism_HermitianLattices_Ext_L3_stdForm_isSymm
import Theorems.hex_70.hex_c2.Thm_Formalism_HermitianLattices_Ext_L3_stdLat_isOrtho


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemV
open NumberField Formalism.HermitianLatticesTheory Formalism.HermitianLattices.Ext.L3
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable [Fact Formalism.HermitianLattices.Ext.L3.HermRepUnram]
namespace Formalism.MainNotions.BridgeLemV
theorem _root_.solution (hK : IsCMUnram K) :
    mass (Formalism.MainNotions.StandardLattice.stdForm K 2) (Formalism.MainNotions.StandardLattice.stdLat K 2) =
      mass (Formalism.MainNotions.StandardLattice.stdForm K 1) (Formalism.MainNotions.StandardLattice.stdLat K 1) * massRatioRightSide K 2 := by
  rw [std_form_eq, std_form_eq, std_lattice_eq, std_lattice_eq]
  obtain ⟨F, _, _, _, hF⟩ := exists_fixF K hK
  obtain ⟨c₁, -, hall⟩ := massConst_all hermRepUnram liStat hK hF
  have mk : ∀ n : ℕ, 1 ≤ n →
      mass (stdForm K n) (stdLat K n) = c₁ * ∏ j ∈ Finset.Icc 2 n, massRatioRightSide K j := by
    intro n hn
    have hs := stdForm_isSymm K n
    have ho := stdLat_isOrtho K n
    have := finiteDimensional_of_ortho ho
    have e := hall n hn _ (stdForm K n) (stdLat K n) hs (isTotPosDef_of_ortho hK hs ho)
      (finrank_of_ortho ho) (isLattice_of_ortho ho) (isIntegralLat_of_ortho ho)
    rw [lamG_eq_one_of_ortho hK hF hs ho, mul_one] at e
    exact e
  rw [mk 2 (by norm_num), mk 1 le_rfl, Finset.Icc_self, Finset.prod_singleton,
    Finset.Icc_eq_empty (by norm_num), Finset.prod_empty, mul_one]
end Formalism.MainNotions.BridgeLemV
