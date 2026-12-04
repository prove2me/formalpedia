-- Prove2me | solution 1 for Formalism.L2.Col.DaG_diaG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:48:52.681452+00:00
-- url     : https://prove2.me/submissions/16dc2c09-ff6b-467a-9d5e-2787cd103636

import Mathlib
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Theorems.hex_d1.hex_a8.Thm_Formalism_L2_Col_DecoSet_dia_mem_dnSetA
import Theorems.hex_62.hex_bb.Thm_Formalism_L2_Col_DaG_apply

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
theorem _root_.solution (P : ST) (q : 𝓞 X.E) (a : 𝓞 X.E ⧸ P.1.asIdeal) (c : DiaG X.E ST) :
    DaG C Λ P q a * diaG C Λ c = diaG C Λ c * DaG C Λ P q a := by
  apply LinearMap.ext
  intro φ
  apply Subtype.ext
  funext d
  rw [Module.End.mul_apply, Module.End.mul_apply, DaG_apply, diaG_apply, DaG_apply]
  refine (Finset.sum_congr rfl fun d' _ => diaG_apply C Λ c φ d').trans ?_
  exact DecoSet.sum_dia (fun d => (DecoSet.dnSetA_finite d P q a).toFinset) c
    (fun d d' => by
      rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
      exact DecoSet.dia_mem_dnSetA c P q a d d')
    (fun d' => (φ : (formGSD C Λ).D → (formGSD C Λ).V) d') d
end Formalism.L2.Col
