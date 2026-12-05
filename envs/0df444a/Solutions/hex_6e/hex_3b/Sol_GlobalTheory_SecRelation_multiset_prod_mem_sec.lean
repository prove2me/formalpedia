-- Prove2me | solution 1 for GlobalTheory.SecRelation.multiset_prod_mem_sec
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:53:16.861613+00:00
-- url     : https://prove2.me/submissions/5c057221-4438-4c76-94db-32ac7616a950

import Mathlib
import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_92.hex_f2.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnTrdegOf
import Definitions.hex_84.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompFin
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_51.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_SectionEqZeroOfGenericFramedPointValues
import Definitions.hex_65.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FnFGFnTrdeg
import Definitions.hex_67.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsHomogeneousAevalEqZero
import Theorems.hex_44.hex_bd.Thm_Formalism_L2_Pj_sec_mul
import Theorems.hex_4c.hex_f2.Thm_GlobalTheory_SecRelation_one_mem_sec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.SecRelation
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
theorem solution {a : (E →+* ℂ) × ℕ → ℕ} {n : ℕ} {σ : Type} (u : σ → Rul Xo c)
    (hu : ∀ i, u i ∈ sec Xo c a n) (s : Multiset σ) :
    (s.map u).prod ∈ sec Xo c (s.card • a) (s.card • n) := by
  induction s using Multiset.induction_on with
  | empty => simpa using one_mem_sec
  | cons i s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, succ_nsmul', succ_nsmul']
    exact sec_mul Xo c _ _ _ _ (hu i) ih
