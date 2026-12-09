-- Prove2me | solution 1 for Formalism.L2.Ker.f_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T17:37:54.300692+00:00
-- url     : https://prove2.me/submissions/ec1a5de8-3428-42db-ab03-f17f96b991a1

import Mathlib
import Definitions.hex_c1.hex_9a.Def_Formalism_LocalToGlobal_KernelLattices_MatrixKernelDiamondCommutation
import Definitions.hex_d8.hex_3b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DoubleCosetDecompositionAll
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_d9.hex_7d.Def_Formalism_LocalToGlobal_Columns_RowFormsSel
import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
import Definitions.hex_af.hex_58.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_MemGoodPrimesOfNoExceptional
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Definitions.hex_28.hex_2d.Def_Formalism_LocalToGlobal_Columns_DecoOwed
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Ker
theorem _root_.solution {d : Deco E n ST SG} (hd : d.Ok) (P : ST) {y y' : Sp E n} (hy : y ∈ d.at P.1) (hy' : y' ∈ d.at P.1) :
    d.f P (y - y') = d.f P y - d.f P y' := by
  have e : y - y' = y + (-1 : 𝓞 E) • y' := by rw [neg_smul, one_smul, sub_eq_add_neg]
  rw [e, hd.f_add P y hy _ (Submodule.smul_mem _ _ hy'), hd.f_smul P _ y' hy', map_neg, map_one, neg_mul, one_mul, sub_eq_add_neg]
end Formalism.L2.Ker
