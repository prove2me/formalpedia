-- Prove2me | solution 1 for Formalism.L2.Col.formGSD_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:13:10.184151+00:00
-- url     : https://prove2.me/submissions/b10094f8-b074-4e25-ab89-141a39887606

import Mathlib
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_0f.hex_89.Def_Formalism_LocalToGlobal_Columns_RowFormsGood

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (C : CoefPk X n (DecoSet X.E n ST SG)) (Λ : LevFam X.E X.K n SG) (hE : C.Eqv)
    (hC : C.DualP) : (formGSD C Λ).Good 1 where
  ok := formGSD_ok C Λ hX hE
  symm := hC.symm
  nondeg := hC.nondeg
  nab_lat := hC.nab_lat
  del_le := hC.del_le
  s_pos := Nat.one_pos
  dual_le d y hy := by
    rw [Nat.cast_one, one_smul]
    have : y ∈ Formalism.HermitianLatticesTheory.dual C.pair (C.Nab d) := hy
    rw [hC.dual d] at this
    exact this
  del_dual d y hy := by
    rw [Nat.cast_one, one_smul]
    show y ∈ Formalism.HermitianLatticesTheory.dual C.pair (C.Nab d)
    rw [hC.dual d]
    exact hy
end Formalism.L2.Col
