-- Prove2me | solution 1 for GlobalTheory.KZ.UnitPres.cg_intCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T18:17:58.417913+00:00
-- url     : https://prove2.me/submissions/a0f41d5a-016a-4042-aaf5-c210e0480d2c

import Mathlib
import Definitions.hex_53.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTPresNuOfPolys
import Definitions.hex_bf.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IwSys2
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_b0.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOneOfIsIntegral
import Definitions.hex_22.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsKummerElementFixedFieldClosedSubgroup
import Definitions.hex_b1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPolynomialPrimitiveRootOfCyclotomicInertia
import Definitions.hex_0d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsClosedInertiaCyclotomicKernel
import Definitions.hex_59.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationPrimitiveRootSubOnePowTotient
import Definitions.hex_1e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApplyProdInv
import Definitions.hex_c2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHtPresNu7
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_c5.hex_01.Thm_Formalism_L2_SG_Pf_NormUnitsOrthogonality_NU_norm_mul
import Theorems.hex_86.hex_2f.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_cast
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_50.hex_e6.Thm_GlobalTheory_GLq_LabelModel_pos
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_SymLin_Rep_out
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ
open scoped Matrix
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.UnitPres
open GlobalTheory.KumUnit
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.KZ.UnitPres
theorem _root_.solution (n : ℕ) (j : ℤ) : Cg (l := l) n (((j : ZMod (l ^ n)).val : ℕ) : Qbar l) (j : Qbar l) := by
  have hpos : 0 < l ^ n := pow_pos (Fact.out : l.Prime).pos n
  haveI : NeZero (l ^ n) := ⟨hpos.ne'⟩
  have h1 : (((j : ZMod (l ^ n)).val : ℕ) : ℤ) - j = ((l ^ n : ℕ) : ℤ) * (-(j / ((l ^ n : ℕ) : ℤ))) := by
    rw [ZMod.val_intCast, Int.emod_def]; ring
  have e : (((j : ZMod (l ^ n)).val : ℕ) : Qbar l) - (j : Qbar l) =
      (l : Qbar l) ^ n * ((-(j / ((l ^ n : ℕ) : ℤ)) : ℤ) : Qbar l) := by
    have := congrArg (Int.cast : ℤ → Qbar l) h1
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Nat.cast_pow] at this
    exact this
  rw [Cg, e, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one (Qbar l) _)
end GlobalTheory.KZ.UnitPres
