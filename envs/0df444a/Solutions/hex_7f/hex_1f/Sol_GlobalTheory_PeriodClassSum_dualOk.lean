-- Prove2me | solution 1 for GlobalTheory.PeriodClassSum.dualOk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T21:32:32.340548+00:00
-- url     : https://prove2.me/submissions/f8bc4f25-fd2e-49af-8fac-791ec9dfd4d2

import Mathlib
import Definitions.hex_19.hex_9d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PeriodPairingUnitLattice
import Definitions.hex_10.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ColumnAvoidanceConditions
import Definitions.hex_40.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MinkowskiBoundComapLattice
import Definitions.hex_d0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeExtensionAlongFieldEmbeddingDuals
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_da.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClassSumPairingFormsLat
import Theorems.hex_a9.hex_6d.Thm_Formalism_L2_Col_Deco_N_act
import Theorems.hex_87.hex_fc.Thm_Formalism_L2_Col_roundPk_del
import Theorems.hex_00.hex_df.Thm_Formalism_L2_Col_roundPk_inv
import Theorems.hex_4b.hex_6e.Thm_Formalism_L2_Col_roundPk_nab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PeriodClassSum
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.IndefiniteRowSideFullHecke
open scoped Matrix ComplexOrder
open GlobalTheory.TestLat.Compare
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (P : LevFam X.E X.K R.r Pr.vGs)
namespace GlobalTheory.PeriodClassSum
theorem _root_.solution (hX : X.Ok) : (dualGSD W Ch sel mu P).Ok :=
  formGSD_ok _ _ hX
    { nab_smul := fun a d => roundPk_nab X _ _ (d.1.N_act a.1.1 a.2)
      del_smul := fun a d => roundPk_del X _ _ (d.1.N_act a.1.1 a.2)
      inv := roundPk_inv X _ _ hX.emb_star }
end GlobalTheory.PeriodClassSum
