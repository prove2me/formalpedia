-- Prove2me | solution 1 for GlobalTheory.T.goodRows_level_sub_principalLevel_hilbertModel
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:37:35.525383+00:00
-- url     : https://prove2.me/submissions/5f55fca0-d488-4322-88fc-5d9437d19b65

import Mathlib
import Definitions.hex_63.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodRowsLevelSubPrincipalLevelHilbertModel
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_c1.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodRowsLevelSubPrincipalLevelHilbertModelStatement
import Theorems.hex_d3.hex_c2.Thm_GlobalTheory_GoodRowsLevel_eeat_sub_principal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult MeasureTheory NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks), R.IsModels → (∀ P, R.EEat P ≤ R.EEat R.triv) ∧ (∀ P, R.EEat P ≤ LinearMap.range R.HE.e) ∧ ∀ P, ∀ S ∈ R.EEat P, ∀ S' ∈ R.EEat P, IsMultIP (R.MY 0) R.ν0 R.fd0 S S' (ipM (R.MY 0) R.ν0 R.fd0 S S') := by
  first | exact @GlobalTheory.GoodRowsLevel.eeat_sub_principal | exact GlobalTheory.GoodRowsLevel.eeat_sub_principal | (intros; apply GlobalTheory.GoodRowsLevel.eeat_sub_principal <;> assumption)
