-- Prove2me | solution 1 for Formalism.IndefR.FWT.exists_chosen_extremal_vector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:22:53.223164+00:00
-- url     : https://prove2.me/submissions/bb1fe091-84a4-44f4-a8bc-5b773485639a

import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
import Theorems.hex_5f.hex_9b.Thm_Formalism_IndefR_FWT_exists_isExtVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.FWT
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.IndefR.Datum Formalism.L2.Pj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
namespace Formalism.IndefR.FWT
theorem _root_.solution (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ) (h : LowSm (R.MW i σ)) : ∃ v, IsChosenExtremalVector R i σ v := by
  by_cases hσ : σ = sg0 D A
  · subst hσ
    by_cases hu : ∃ u, IsExtVec (R.MW i (sg0 D A)) u ∧ ExtremalVectorPairsToDelta R i u
    · obtain ⟨u, h1, h2⟩ := hu
      exact ⟨u, h1, fun _ _ => h2⟩
    · obtain ⟨v, hv⟩ := exists_isExtVec _ h
      exact ⟨v, hv, fun _ h' => absurd h' hu⟩
  · obtain ⟨v, hv⟩ := exists_isExtVec _ h
    exact ⟨v, hv, fun h' => absurd h' hσ⟩
end Formalism.IndefR.FWT
