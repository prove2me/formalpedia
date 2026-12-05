-- Prove2me | solution 1 for GlobalTheory.T.isPointOfDecoratedLattice_unique
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:30:05.032193+00:00
-- url     : https://prove2.me/submissions/a5ee9063-660b-47ca-8bef-6d30f27c31ec

import Mathlib
import Definitions.hex_e6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPointOfDecoratedLatticeUnique
import Mathlib
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReferenceCharactersFactorTame
import Definitions.hex_5b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPointOfDecoratedLatticeUniqueStatement
import Theorems.hex_cf.hex_36.Thm_GlobalTheory_Mem_Col2_PtUniq_isPtOf_unique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000
theorem solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E] (hc : Formalism.BasicNotions.CMData F E) {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))} (g : GL (Fin n) (Formalism.L2.DIV.AfE F E)) (p p' : Formalism.L2.Col.DecoF E n ST SG Q), GlobalTheory.Mem.Col2.IsPtOf hc g p → GlobalTheory.Mem.Col2.IsPtOf hc g p' → p = p' := by
  first | exact @GlobalTheory.Mem.Col2.PtUniq.isPtOf_unique | exact GlobalTheory.Mem.Col2.PtUniq.isPtOf_unique | (intros; apply GlobalTheory.Mem.Col2.PtUniq.isPtOf_unique <;> assumption)
