-- Prove2me | solution 1 for PositivityTheory.ThKF.archimedean_matched_maps_compare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:01:49.849351+00:00
-- url     : https://prove2.me/submissions/762e1518-0fdd-484c-9b41-794aafd7ac47

import Definitions.hex_d7.hex_8f.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_RealTrans
import Definitions.hex_f4.hex_b1.Def_Development_WeilBound_ThetaLifts_Reductions_JoinDef
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_ThetaLifts_Reductions_ArchimedeanMatchedMapsCompare
import Theorems.hex_e5.hex_4e.Thm_PositivityTheory_ThKF_inf_uniq2
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_5c.hex_cd.Thm_GlobalTheory_NormSum_Pair_eqv
import Theorems.hex_d2.hex_63.Thm_P2M_PositivityTheory_ThKG_pairV__640b72633b7a
import Theorems.hex_bb.hex_69.Thm_PositivityTheory_ThKF_L2_emb
import Theorems.hex_5c.hex_bc.Thm_PositivityTheory_ThKF_exists_linop
import Theorems.hex_c8.hex_79.Thm_PositivityTheory_ThKF_ker_of_eq
import Theorems.hex_d6.hex_e6.Thm_PositivityTheory_ThKF_maxInfP
import Theorems.hex_f2.hex_2c.Thm_PositivityTheory_ThKF_schur_match
import Theorems.hex_81.hex_d8.Thm_PositivityTheory_ThKG_pairV
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKG
open scoped Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
namespace PositivityTheory.ThKF
theorem _root_.solution (hH : PositivityTheory.ThKR.JoinTri) (hO : ArchOp) (hL : ArchLie) (hQ : ArchUniq) (hC : PolCount)
    {R R₂ : RealMaps F a a'} {Rf : FinMaps F a a'} (m : IsMatched B G X om om' R Rf) (m₂ : IsMatched B G X om om' R₂ Rf) :
    ∃ (e : R.Pi →ₗ[ℂ] R₂.Pi) (c : ℂ), c ≠ 0 ∧ (∀ x ∈ G.M.Pol B.ψ B.emb, e (R.p x) = R₂.p x) ∧
      ∀ x ∈ G.M'.Pol B.ψ B.emb, e (R.p' x) = c • R₂.p' x := by
  have p1 := pairV m.triple
  have p2 := pairV' m.triple
  choose A hA using exists_linop hO hL hQ p1
  choose A' hA' using exists_linop hO hL hQ p2
  haveI := m₂.real.nontriv
  have eqv : ∀ {R : RealMaps F a a'}, IsRealMaps B G om om' R → ∀ i (x : G.M.Pol B.ψ B.emb) (x' : G.M'.Pol B.ψ B.emb),
      R.p x = R.p' x' → R.p (A i x) = R.p' (A' i x') := fun h i x x' => by
    have x1 := ((hA i x).2 _).2 rfl
    have x2 := ((hA' i x').2 _).2 rfl
    rcases i with γ | k
    exacts [h.lie γ γ.2 x x.2 x' x'.2 _ _ x1 x2, h.cpt k k.2 x x.2 x' x'.2 _ _ x1 x2]
  exact schur_match _ _ R.p R.p' R₂.p R₂.p' m.real.quot.onto m.real.quot'.onto m₂.real.quot.onto m₂.real.quot'.onto
    (fun x hx => (ker_of_eq (inf_uniq2 hO hL hQ p1 (hH F E σ B a a' G X om om' m.triple).1
      (maxInfP hO hL hQ m).1 (maxInfP hO hL hQ m₂).1) x hx).1)
    (ker_of_eq (inf_uniq2 hO hL hQ p2 (hH F E σ B a a' G X om om' m.triple).2
      (maxInfP hO hL hQ m).2 (maxInfP hO hL hQ m₂).2))
    A (fun i x => A' i x) (fun i x => (hA i x).1) (fun i x => (hA' i x).1) (eqv m.real) (eqv m₂.real)
    (fun N hN => m.real.irred N
      (fun γ hγ f hf y e hp => by rw [((hA (.inl ⟨γ, hγ⟩) ⟨f, hf⟩).2 y).1 e]; exact hN _ ⟨f, hf⟩ hp)
      fun k hk f hf y e hp => by rw [((hA (.inr ⟨k, hk⟩) ⟨f, hf⟩).2 y).1 e]; exact hN _ ⟨f, hf⟩ hp)
    (hC F E σ B _ _ _ _ _ _ _ om _ _ _ _ p1)
end PositivityTheory.ThKF
