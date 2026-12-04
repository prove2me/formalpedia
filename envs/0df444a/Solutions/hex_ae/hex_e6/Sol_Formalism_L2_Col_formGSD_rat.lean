-- Prove2me | solution 1 for Formalism.L2.Col.formGSD_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:45:51.553384+00:00
-- url     : https://prove2.me/submissions/77260aba-3c08-4e8f-89de-c0b72fbdd415

import Mathlib
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_0f.hex_89.Def_Formalism_LocalToGlobal_Columns_RowFormsGood
import Theorems.hex_03.hex_ed.Thm_Formalism_L2_Col_rf_root_mem_cmMax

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
theorem _root_.solution (hX : X.Ok) (C : CoefPk X n (DecoSet X.E n ST SG)) (Λ : LevFam X.E X.K n SG) (hC : C.RatP) :
    (formGSD C Λ).Rat where
  pair_rat := hC.pair_rat
  act_rat g i j := by
    show C.bV.repr (((Λ.chr g.2 : X.Kˣ) : X.K) • C.rho g.1 (C.bV j)) i ∈ cmMax X.K
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    obtain ⟨m, hm, hc⟩ := LevFam.chr_root Λ g.2
    exact mul_mem (rf_root_mem_cmMax hX hm hc) (hC.act_rat g.1 i j)
  pos := hC.pos
end Formalism.L2.Col
