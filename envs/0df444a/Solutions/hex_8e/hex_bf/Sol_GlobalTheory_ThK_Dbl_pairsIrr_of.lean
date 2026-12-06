-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.pairsIrr_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:15:37.597188+00:00
-- url     : https://prove2.me/submissions/5b14574c-a011-4078-9629-b38f0d39f582

import Definitions.hex_d7.hex_2d.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsL
import Definitions.hex_64.hex_4b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_PlaneRemovalConfiguration
import Definitions.hex_5d.hex_bc.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsB
import Theorems.hex_29.hex_b9.Thm_GlobalTheory_ThK_Dbl_Prs_fill
import Theorems.hex_31.hex_07.Thm_GlobalTheory_ThK_Dbl_Prs_polMatch_add_smul
import Theorems.hex_a7.hex_44.Thm_GlobalTheory_ThK_Dbl_Prs_polMatch_big
import Theorems.hex_f8.hex_e4.Thm_GlobalTheory_ThK_Dbl_Prs_polMatch_iff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.ThK.Dbl
open scoped TensorProduct Classical
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl.Dens
open PositivityTheory.ThKF (ArchOp PureAct)
open PositivityTheory.ThK (LocRepEx)
namespace Prs
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {a a' : ℕ}
  {B : Base F E} {R : RealMaps F a a'} {Rf : FinMaps F a a'} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W}
  {om' : Rep σ G.V' G.W}
theorem pairs_lin (hm : IsMatched B G X om om' R Rf) {y y'} (h : y ∈ pairs B G X R Rf) (h' : y' ∈ pairs B G X R Rf) (c : ℂ) :
    y + c • y' ∈ pairs B G X R Rf :=
  ⟨add_mem h.1 (Submodule.smul_mem _ c h'.1), polMatch_add_smul hm h.2 h'.2 c⟩
end Prs
end GlobalTheory.ThK.Dbl
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct Classical
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl.Dens
open PositivityTheory.ThKF (ArchOp PureAct)
open PositivityTheory.ThK (LocRepEx)
open Prs
theorem solution (hL : LocRepEx) (hP : PureAct) (hO : ArchOp) (hF : PolFin) : PairsIrr := by
  intro F E _ _ _ _ _ σ B a a' G X om om' R Rf hm hp hq N hsub hnull hst
  refine or_iff_not_imp_left.2 fun hn y hy => ?_
  push Not at hn
  obtain ⟨y₀, h0, n0⟩ := hn
  obtain ⟨T₀, hT₀, H₀⟩ := polMatch_big hm (hsub h0).2
  obtain ⟨T₁, -, H₁⟩ := polMatch_big hm hy.2
  have hT : X.T ⊆ T₀ ∪ T₁ := hT₀.trans Finset.subset_union_left
  obtain ⟨ξ₀, c0, -⟩ := H₀ _ (Finset.subset_union_left (s₂ := T₁))
  obtain ⟨ξ, c1, -⟩ := H₁ _ (Finset.subset_union_right (s₁ := T₀))
  obtain ⟨_, ⟨z, hz, rfl⟩, c2⟩ := fill hL hP hO hF hm hp hq _ (N.map (LinearMap.fst _ _ _))
    (by rintro h _ ⟨z, hz, rfl⟩; exact ⟨_, hst z hz h, rfl⟩) ⟨y₀, h0, rfl⟩ c0
    (fun e => n0 (polMatch_iff.2 ⟨_, hT, ξ₀, c0, e ▸ zero_mem _⟩)) ξ
  have h1 := hnull _ (pairs_lin hm hy (hsub hz) (-1))
    (polMatch_iff.2 ⟨_, hT, 0, by simpa [sub_eq_add_neg] using sub_mem c1 c2, zero_mem _⟩)
  simpa using N.add_mem h1 hz
