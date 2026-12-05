-- Prove2me | solution 1 for GlobalTheory.SympGen.sp_of_mem_closure
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:46:52.558397+00:00
-- url     : https://prove2.me/submissions/d854f4b7-e444-4615-9270-b19d85a8bbad

import Mathlib
import Definitions.hex_88.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisedOne
import Definitions.hex_83.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticBlockGeneratorsLagrangianNormalF
import Definitions.hex_db.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticMemClosureGenerators
import Theorems.hex_de.hex_15.Thm_GlobalTheory_SympGen_Sp_mul
import Theorems.hex_9c.hex_11.Thm_GlobalTheory_SympGen_sp_of_mem_gens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory GlobalTheory.SympGen
variable {F : Type} [Field F] {κ : Type} [Fintype κ] [DecidableEq κ]
theorem solution {g : Matrix (κ ⊕ κ) (κ ⊕ κ) F}
    (hg : g ∈ Submonoid.closure (GlobalTheory.AdelicSvN.gens F κ)) : Sp g := by
  induction hg using Submonoid.closure_induction with
  | mem x hx => exact sp_of_mem_gens hx
  | one => simp [Sp]
  | mul x y _ _ hx hy => exact hx.mul hy
