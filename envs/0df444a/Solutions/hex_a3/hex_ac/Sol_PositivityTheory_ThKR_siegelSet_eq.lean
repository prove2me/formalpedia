-- Prove2me | solution 1 for PositivityTheory.ThKR.siegelSet_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:27:33.655896+00:00
-- url     : https://prove2.me/submissions/e0c12aba-a3e8-46f1-b393-9cd54355277a

import Definitions.hex_f8.hex_9b.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelPar
import Definitions.hex_60.hex_18.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelHaar
import Definitions.hex_d7.hex_9c.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelOfCore
import Theorems.hex_e4.hex_2e.Thm_PositivityTheory_ThKEst_Sieg_isTorusElt_unique
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.SiegelSet GlobalTheory.Orb Matrix
open Formalism.UG (cT)
open PositivityTheory.ThKEst PositivityTheory.ThKEst.Sieg
open PositivityTheory PositivityTheory.ThKR
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n r : ℕ} {J : Matrix (Fin n) (Fin n) E} {X Y : Matrix (Fin n) (Fin r) E}
open scoped Pointwise
namespace PositivityTheory.ThKR
theorem _root_.solution (h : IsCMExt F E σ) (hJ : IsHermND σ J) (hW : IsWittFrame σ J X Y) {a : (Fin r → ℝ) → GAd σ J}
    (ha : IsTorus σ J X Y a) (K : Subgroup (GAd σ J)) (Ω : Set (GAd σ J)) (c : ℝ) :
    siegelSet σ J X Y Ω c K = Ω * a '' {s : Fin r → ℝ | (fun i => Real.exp (s i)) ∈ cone r c} * (K : Set (GAd σ J)) := by
  ext g
  constructor
  · rintro ⟨p, hp, t, ht, b, hb, k, hk, rfl⟩
    have et : (fun i => Real.exp (Real.log (t i))) = t := funext fun i => Real.exp_log (ht.1 i)
    have h3 : IsTorusElt σ J X Y t (a fun i => Real.log (t i)) := by
      have h4 := ha.tor (fun i => Real.log (t i))
      beta_reduce at h4
      rwa [et] at h4
    have hb' : b = a (fun i => Real.log (t i)) := isTorusElt_unique h hJ hW hb h3
    have hs : (fun i => Real.log (t i)) ∈ {s : Fin r → ℝ | (fun i => Real.exp (s i)) ∈ cone r c} := by
      show (fun i => Real.exp (Real.log (t i))) ∈ cone r c
      rw [et]
      exact ht
    exact ⟨p * b, ⟨p, hp, b, ⟨_, hs, hb'.symm⟩, rfl⟩, k, hk, rfl⟩
  · rintro ⟨_, ⟨p, hp, _, ⟨s, hs, rfl⟩, rfl⟩, k, hk, rfl⟩
    exact ⟨p, hp, _, hs, a s, ha.tor s, k, hk, rfl⟩
end PositivityTheory.ThKR
