-- Prove2me | solution 1 for Formalism.L2.SG.FixedDecomposition.wfr_perp_Xplus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:59:19.322457+00:00
-- url     : https://prove2.me/submissions/589802c1-e546-4c4e-bd4c-0da799adac67

import Mathlib
import Definitions.hex_66.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SchurNFCOf
import Definitions.hex_ad.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NinfConjIff
import Definitions.hex_42.hex_3c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KppOffCOfSteps
import Definitions.hex_a0.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HaarRelevantTerms
import Definitions.hex_c5.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ShiftCore
import Definitions.hex_c5.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FixedDecomposition
import Theorems.hex_e5.hex_b2.Thm_Formalism_HermitianLatticeCounting_P_S4aux_orth_span
import Theorems.hex_df.hex_14.Thm_PI_SchurPlaces_Geo_Xplus_span
import Theorems.hex_40.hex_51.Thm_PI_SchurPlaces_Geo_orth_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.Pf.UkEmb
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.FixedDecomposition
open PI.SchurPlaces PI.SchurPlaces.Geo Formalism.L2.SG.KappaOffDiagonal Formalism.L2.SG.TermOp.Vanish
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) {u u' : D.what₂.Word} {Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V}
  (q : GCar X u u' (X.Fu u) (X.Fu u') Λ Λ') (v : InfinitePlace X.B.I.F)
namespace Formalism.L2.SG.FixedDecomposition
theorem _root_.solution (b : Fin D.R.k) : ∀ p ∈ (lf D (X.Fu u)).fl.Xplus,
    hJ (X.B.I.ε v) (rvc X v p) (X.wfr u v b) = 0 := by
  intro p hp
  rw [Xplus_span] at hp
  refine orth_span X v _ ?_ p hp
  rintro s (⟨a, rfl⟩ | hs)
  · show hJ _ (rv X.B.I v (X.crd ((X.Fu u).e a))) _ = 0
    rw [X.Fu_e u]
    exact ((X.wfr_perp u v b).1 a).1
  · rw [Set.mem_singleton_iff] at hs
    subst hs
    show hJ _ (rv X.B.I v (X.crd (X.Fu u).z)) _ = 0
    rw [X.flagZVector u]
    exact (X.wfr_perp u v b).2
end Formalism.L2.SG.FixedDecomposition
