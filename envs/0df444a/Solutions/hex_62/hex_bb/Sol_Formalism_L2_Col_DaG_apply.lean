-- Prove2me | solution 1 for Formalism.L2.Col.DaG_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:12:56.001442+00:00
-- url     : https://prove2.me/submissions/a31df0a7-0b6d-4732-8e21-9ea5c74a75a8

import Mathlib
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Theorems.hex_d2.hex_fa.Thm_Formalism_L2_Col_LocOp_ofNbr_op_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
  (C : CoefPk X n (DecoSet X.E n ST SG)) (Λ : LevFam X.E X.K n SG)
namespace Formalism.L2.Col
theorem _root_.solution (P : ST) (q : 𝓞 X.E) (a : 𝓞 X.E ⧸ P.1.asIdeal) (φ : (formGSD C Λ).EqFun)
    (d : DecoSet X.E n ST SG) :
    ((DaG C Λ P q a φ : (formGSD C Λ).EqFun) : (formGSD C Λ).D → (formGSD C Λ).V) d =
      ∑ d' ∈ (DecoSet.dnSetA_finite d P q a).toFinset, (φ : (formGSD C Λ).D → (formGSD C Λ).V) d' := by
  unfold DaG
  exact LocOp.ofNbr_op_apply (S := formGSD C Λ) (S' := formGSD C Λ) _ _ _ _ _ φ d
end Formalism.L2.Col
