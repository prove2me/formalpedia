-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CV.Glob2Aux.isClosedEmbedding_slice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:25:44.7912+00:00
-- url     : https://prove2.me/submissions/9574314f-7110-44c9-b342-7e81cceb35de

import Definitions.hex_d4.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_OneVanish
import Definitions.hex_1d.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_IsClosedEmbeddingSlice
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CV PositivityTheory.Rg.BcB.CV.Glob2Aux
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 PositivityTheory.Rg.BcB.CV
namespace PositivityTheory.Rg.BcB.CV.Glob2Aux
theorem _root_.solution {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] (c : Y) :
    Topology.IsClosedEmbedding (fun x : X => (x, c)) := by
  refine ⟨isEmbedding_prodMkLeft c, ?_⟩
  have : Set.range (fun x : X => (x, c)) = Set.univ ×ˢ {c} := by
    ext p; constructor
    · rintro ⟨x, rfl⟩; exact ⟨trivial, rfl⟩
    · rintro ⟨-, hp⟩; exact ⟨p.1, Prod.ext rfl (Set.mem_singleton_iff.1 hp).symm⟩
  rw [this]; exact isClosed_univ.prod isClosed_singleton
end PositivityTheory.Rg.BcB.CV.Glob2Aux
