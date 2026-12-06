-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.K.FontaineRestriction.exists_resBridge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:39:57.005658+00:00
-- url     : https://prove2.me/submissions/49bbedde-a71e-4cc0-b887-32626817cd7a

import Mathlib
import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_16.hex_92.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_WdRestrict
import Definitions.hex_15.hex_7e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocD
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_be.hex_df.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_FontaineRestriction
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_7d.hex_43.Thm_GlobalTheory_PlaceBridge_algEquiv_ext
import Theorems.hex_56.hex_ab.Thm_GlobalTheory_PlaceBridge_denseRange_embedding
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_0f.hex_1e.Thm_P2M_Formalism_BasicNotions_Examples__LB_isAlgClosureQ_74b0853cbd95
import Theorems.hex_02.hex_3a.Thm_P2M_Formalism_BasicNotions_Examples__LB_mem_nclo_3cc3277ee635


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.Pst
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K PositivityTheory.Pf1.CLGD.K.FontaineRestriction
variable {E E' Ω : Type} [Field E] [NumberField E] [Field E'] [NumberField E'] [Field Ω]
  [Algebra E E'] [Algebra E Ω] [Algebra E' Ω] [IsScalarTower E E' Ω] [IsAlgClosure E Ω] [IsAlgClosure E' Ω]
namespace PositivityTheory.Pf1.CLGD.K.FontaineRestriction
theorem _root_.solution {l : ℕ} [Fact l.Prime] {A : ValuationSubring Ω} {O : Type} [CommRing O] [Algebra ℤ_[l] O]
    [TopologicalSpace O] (Bw : LocBridge l E Ω (Dec (F := E) A) O) (hj : Induces Bw) :
    ∃ (LL : FinExt l) (Bw' : LocBridge l E' Ω (Dec (F := E') A) ↥(OL LL)),
      Induces Bw' ∧ PositivityTheory.Pf1.CLGD.WdRestrict.IsResBridge Bw Bw' := by
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
  haveI : IsAlgClosure ℚ Ω := Formalism.BasicNotions.Examples₂.LB.isAlgClosureQ E' Ω
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed E
  have hA : ∀ x, x ∈ A ↔ ‖Bw.j x‖ ≤ 1 := hj
  haveI := Formalism.BasicNotions.Examples₂.LB.KwF_fin (E := E') Bw.j
  refine ⟨Formalism.BasicNotions.Examples₂.LB.nclo (Formalism.BasicNotions.Examples₂.LB.KwF (E := E') Bw.j),
    Formalism.BasicNotions.Examples₂.LB.bridgeOf (E := E') hA _ (Formalism.BasicNotions.Examples₂.LB.mem_nclo _), hA, fun g => ?_⟩
  refine congrArg (fun τ => τ) (GlobalTheory.PlaceBridge.algEquiv_ext (GlobalTheory.PlaceBridge.denseRange_embedding Bw.j)
    fun x => ?_)
  exact (Formalism.BasicNotions.Examples₂.LB.eDec_comm hA g x).trans
    (Bw.e_comm (PositivityTheory.Pf1.CLGD.WdRestrict.resDec E A g) x).symm
end PositivityTheory.Pf1.CLGD.K.FontaineRestriction
