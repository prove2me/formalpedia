-- Prove2me | solution 1 for GlobalTheory.Mem.ColTie.ipLev_zOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:27:57.126286+00:00
-- url     : https://prove2.me/submissions/27830e38-1928-40b9-aff1-7fb190703eee

import Mathlib
import Definitions.hex_7f.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfBases
import Definitions.hex_be.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowFormClassSumPrincipalEqCardMulLevelStatement
import Definitions.hex_67.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChainLevelFamilyExtension
import Definitions.hex_94.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsTrueColsRowInt
import Definitions.hex_e9.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivFormsTie
import Theorems.hex_d7.hex_6e.Thm_GlobalTheory_Mem_ColTie_ipK_zOf
import Theorems.hex_c2.hex_1a.Thm_GlobalTheory_Mem_LiftForms_csum_lvlForm
import Theorems.hex_6a.hex_92.Thm_GlobalTheory_T_rowFormClassSum_principal_eq_card_mul_level
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.R3
open scoped ComplexOrder Matrix
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ColTie
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (P : LevFam X.E X.K R.r Pr.vGs) (hX : X.Ok)
namespace GlobalTheory.Mem.ColTie
theorem _root_.solution (x y : Fin (dimP W Ch sel mu P hX) → X.K) :
    ipLev W Ch sel mu P hX (zOf W Ch sel mu P hX x) (zOf W Ch sel mu P hX y) =
      Formalism.DivisionValues.hform (HPm W Ch sel mu P hX) x y := by
  have hP : (Nat.card P.grp : X.K) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  refine mul_left_cancel₀ hP ?_
  rw [← GlobalTheory.T.rowFormClassSum_principal_eq_card_mul_level W Ch sel mu P hX, ipK_zOf]
  exact LiftForms.csum_lvlForm _ _ _ _ x y
end GlobalTheory.Mem.ColTie
